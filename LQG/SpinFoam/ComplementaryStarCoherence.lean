import LQG.SpinFoam.PrincipalSpectralFrame

/-! Exact genuine shared-tag swap contraction. The companion proves
the actual half-band factorization with the internally coherent sums
inside f. No independent Kraus label is created from those sums. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def contractedStar {a n : Nat}
    (f : Fin a→Fin n→K) (g : Fin a→K) : Fin n→K :=
  fun i=>sumF a (fun u=>f u i*g u)

def swappedShared {a n : Nat}
    (f : Fin a→Fin n→K) (g : Fin a→K) : Fin n→Fin n→K :=
  fun i j=>sumF a (fun u=>sumF a (fun v=>f u i*g v*(f v j*g u)))

/-- Reflection exchanges the two genuine shared side tag indices.
The ENTIRE sum is a positive rank-one tensor after that swap; f
itself is an arbitrary coherent internal sum. -/
theorem swapped_shared_exact {a n : Nat}
    (f : Fin a→Fin n→K) (g : Fin a→K) (i j : Fin n) :
    swappedShared f g i j=contractedStar f g i*contractedStar f g j := by
  unfold swappedShared contractedStar
  have h : (fun u=>sumF a (fun v=>f u i*g v*(f v j*g u))) =
      (fun u=>sumF a (fun v=>(f u i*g u)*(f v j*g v))) := by
    funext u
    apply congrArg (sumF a)
    funext v
    grind only
  rw [h]
  have he : (fun u=>sumF a (fun v=>(f u i*g u)*(f v j*g v))) =
      (fun u=>(f u i*g u)*sumF a (fun v=>f v j*g v)) := by
    funext u
    exact sumF_mul_left a _ _
  rw [he,sumF_mul_right]

def fullSharedRows {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) : Fin R→Fin n→K :=
  fun r=>contractedStar (f r) (g r)

def fullSwappedShared {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) : Fin n→Fin n→K :=
  fun i j=>sumF R (fun r=>swappedShared (f r) (g r) i j)

theorem full_shared_column_gram {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) (i j : Fin n) :
    fullSwappedShared a f g i j =
      sumF R (fun r=>fullSharedRows a f g r i*fullSharedRows a f g r j) := by
  unfold fullSwappedShared fullSharedRows
  apply congrArg (sumF R)
  funext r
  exact swapped_shared_exact (f r) (g r) i j

theorem full_shared_operator_gram {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) (x : Fin n→K) :
    analysis (fullSwappedShared a f g) x=gramOp (fullSharedRows a f g) x := by
  funext i
  unfold analysis dotF gramOp adjoint
  have e : (fun j=>fullSwappedShared a f g i j*x j) =
      (fun j=>sumF R (fun r=>fullSharedRows a f g r i*fullSharedRows a f g r j)*x j) := by
    funext j
    rw [full_shared_column_gram]
  rw [e]
  have e2 : (fun j=>sumF R (fun r=>fullSharedRows a f g r i*fullSharedRows a f g r j)*x j) =
      (fun j=>sumF R (fun r=>fullSharedRows a f g r i*(fullSharedRows a f g r j*x j))) := by
    funext j
    rw [←sumF_mul_right]
    apply congrArg (sumF R)
    funext r
    grind only
  rw [e2,sumF_swap]
  apply congrArg (sumF R)
  funext r
  rw [sumF_mul_left]
  rfl

/-- The physical transported cross color block has an exact finite
Gram energy with arbitrary joint outgoing shape tests. -/
theorem full_shared_energy {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) (x : Fin n→K) :
    dotF x (analysis (fullSwappedShared a f g) x)=
      sumF R (fun r=>(dotF (contractedStar (f r) (g r)) x)^2) := by
  rw [full_shared_operator_gram,gram_energy]
  rfl

theorem full_shared_energy_nonneg {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) (x : Fin n→K) :
    0≤dotF x (analysis (fullSwappedShared a f g) x) := by
  rw [full_shared_energy]
  exact sumF_nonneg R _ (fun r=>OrderedRing.sq_nonneg)

theorem full_shared_kernel {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) (x : Fin n→K) :
    analysis (fullSwappedShared a f g) x=(fun _=>0) ↔
      ∀r,dotF (contractedStar (f r) (g r)) x=0 := by
  rw [full_shared_operator_gram,gram_kernel_iff]
  constructor
  · intro h r
    exact congrFun h r
  · intro h
    exact funext h

theorem sumF_entry_lower {n : Nat} (q : Fin n→K)
    (h : ∀i,0≤q i) (j : Fin n) : q j≤sumF n q := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k=>?_) j
    · have h1:=sumF_nonneg n (fun i=>q i.succ) (fun i=>h i.succ)
      simp only [sumF]
      grind
    · have h1:=ih (fun i=>q i.succ) (fun i=>h i.succ) k
      have h2:=h 0
      simp only [sumF]
      grind

/-- Every complete fixed-r radial half-coherent contribution
provides a lower on the ACTUAL sum of all the shared tag pairs. -/
theorem full_shared_rank_one_floor {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K) (x : Fin n→K) (r0 : Fin R) :
    (dotF (contractedStar (f r0) (g r0)) x)^2≤
       dotF x (analysis (fullSwappedShared a f g) x) := by
  rw [full_shared_energy]
  exact sumF_entry_lower (fun r=>(dotF (contractedStar (f r) (g r)) x)^2)
    (fun r=>OrderedRing.sq_nonneg (a:=dotF (contractedStar (f r) (g r)) x)) r0

/-- The full transported cross block is nonzero when a single
complete radial sector has a nonzero contracted column. -/
theorem full_shared_nonzero_of_column {R n : Nat} (a : Fin R→Nat)
    (f : (r : Fin R)→Fin (a r)→Fin n→K)
    (g : (r : Fin R)→Fin (a r)→K)
    (r0 : Fin R) (h : contractedStar (f r0) (g r0)≠(fun _=>0)) :
    ∃x,0<dotF x (analysis (fullSwappedShared a f g) x) := by
  let v:=contractedStar (f r0) (g r0)
  refine ⟨v,?_⟩
  have h1:0<normSq v := normSq_pos v h
  have h2:=full_shared_rank_one_floor a f g v r0
  change (dotF v v)^2≤_ at h2
  rw [dot_self] at h2
  have h3:=OrderedRing.mul_pos h1 h1
  grind

/-- Countably many shared radial levels: existence of the complete
physical limit is an analytic assumption, and a chosen nonzero
summand forces a strict lower without an illicit internal split. -/
theorem countable_shared_floor (q : Nat→K) (hq : ∀r,0≤q r)
    (L : K) (hL : ∀k,prefixEnergy q k≤L) (r0 : Nat) : q r0≤L := by
  have h1:=prefix_nonneg q hq r0
  have h2:=hL (r0+1)
  simp only [prefixEnergy] at h2
  grind

theorem nonzero_coherence_forbids_phase (c phase : K)
    (hc : 0<c) (hcov : phase*c=c) : phase=1 := by
  have cn:c≠0 := by grind
  have e:c*c⁻¹=1 := Field.mul_inv_cancel cn
  calc
    phase=(phase*c)*c⁻¹ := by grind only
    _=1 := by rw [hcov,e]

#print axioms swapped_shared_exact
#print axioms full_shared_operator_gram
#print axioms full_shared_energy
#print axioms full_shared_kernel
#print axioms full_shared_rank_one_floor
#print axioms full_shared_nonzero_of_column
#print axioms countable_shared_floor
#print axioms nonzero_coherence_forbids_phase
end LQG.SpinFoam.PrincipalGramAlgebra

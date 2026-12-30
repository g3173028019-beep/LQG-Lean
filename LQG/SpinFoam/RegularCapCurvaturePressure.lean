import LQG.SpinFoam.GrowingFullCapVolume

/- Finite proof nuclei for the true regular intrinsic-shape and
opposite-curvature event of the full original EPRL cap. -/
namespace LQG.SpinFoam.RegularCapCurvaturePressure
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
open LQG.SpinFoam.GrowingMatchedEquatorReturn LQG.SpinFoam.PointwiseMirrorFullTransfer
set_option linter.unusedSectionVars false

abbrev V3:=Int×Int×Int
def normals : Fin 4→V3 :=
  fun i=>match i.val with
  | 0 => (1,1,1)
  | 1 => (1,-1,-1)
  | 2 => (-1,1,-1)
  | _ => (-1,-1,1)

def dot3 (a b : V3) : Int := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross3 (a b : V3) : V3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def add3 (a b : V3) : V3 := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

theorem regular_gram_triple :
    (∀ i : Fin 4,dot3 (normals i) (normals i)=3) ∧
    (∀ i j : Fin 4,i≠j→dot3 (normals i) (normals j)= -1) ∧
    add3 (add3 (normals 0) (normals 1)) (add3 (normals 2) (normals 3))=(0,0,0) ∧
    (dot3 (normals 0) (cross3 (normals 2) (normals 3)))^2=16 ∧ 3^3=27 := by decide

set_option maxHeartbeats 1200000 in
theorem actual_cap_curvature_incidence :
    (nodes.filter (fun x=>sideDegree allFaces x==4)).length=6 ∧
    (nodes.filter (fun x=>sideDegree allFaces x==6)).length=8 ∧
    sideDegree rFaces 1=6 ∧ sideDegree sFaces 1=0 ∧
    sideDegree rFaces 13=6 ∧ sideDegree sFaces 13=0 ∧
    sideDegree rFaces 5=4 ∧ sideDegree sFaces 5=0 ∧
    sideDegree rFaces 9=4 ∧ sideDegree sFaces 9=0 ∧
    (allFaces.filter (fun t=>hasV t 5 && hasV t 11)).length=0 := by decide +kernel

/-- In a centered tensor-word expansion, any nonzero expectation
requires multiplicity at least two at every used fundamental slot.
Thus a word with 2r factors uses at most r different slots. -/
theorem no_singleton_count (counts : List Nat)
    (h : ∀ c∈counts, 2≤c) :
    2*counts.length≤counts.sum := by
  induction counts with
  | nil => decide
  | cons c cs ih =>
    have hc:=h c (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem used_slot_bound (counts : List Nat) (r : Nat)
    (h : ∀ c∈counts,2≤c) (hn : counts.sum=2*r) :
    counts.length≤r := by
  have e:=no_singleton_count counts h
  omega

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem sum_ge_component {m : Nat} (f : Fin m→K)
    (h : ∀ k,0≤f k) (i : Fin m) :
    f i≤sumF m f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have h0:=h 0
    have ht:=sumF_nonneg m (fun k=>f k.succ) (fun k=>h k.succ)
    refine Fin.cases ?_ ?_ i
    · simp only [sumF]
      grind
    · intro k
      have hk:=ih (fun j=>f j.succ) (fun j=>h j.succ) k
      simp only [sumF]
      grind

/-- An actual low spectral aggregate error bounds every constituent
angle/volume error norm simultaneously, without postulating commutation. -/
theorem aggregate_error_control {m n : Nat} (E : Fin m→Fin n→K)
    (eps : K) (h : sumF m (fun i=>normSq (E i))≤eps) (i : Fin m) :
    normSq (E i)≤eps := by
  have e:=sum_ge_component (fun i=>normSq (E i)) (fun i=>normSq_nonneg (E i)) i
  grind

/-- Cleared Chebyshev bound for the true curvature observable,
using only its own spectral weights and separation from wrong sign. -/
theorem wrong_sign_mass {m : Nat} (p err bad : Fin m→K) (eta : K)
    (hp : ∀ i,0≤p i) (_heta : 0<eta)
    (hb : ∀ i,bad i=0 ∨ bad i=1)
    (hsep : ∀ i,bad i=1→eta^2≤err i^2) :
    eta^2*sumF m (fun i=>p i*bad i) ≤ sumF m (fun i=>p i*err i^2) := by
  rw [← sumF_mul_left]
  apply sumF_mono
  intro i
  rcases hb i with hi|hi
  · rw [hi]
    have h:=OrderedRing.mul_nonneg (hp i) (OrderedRing.sq_nonneg (a:=err i))
    grind only
  · rw [hi]
    have h:=OrderedRing.mul_le_mul_of_nonneg_left (hsep i hi) (hp i)
    grind only

#print axioms regular_gram_triple
#print axioms actual_cap_curvature_incidence
#print axioms used_slot_bound
#print axioms aggregate_error_control
#print axioms wrong_sign_mass
end LQG.SpinFoam.RegularCapCurvaturePressure

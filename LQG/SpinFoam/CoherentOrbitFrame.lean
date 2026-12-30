import LQG.SpinFoam.PrincipalGramComplex
import LQG.SpinFoam.PrincipalSpectralFrame

/-! Finite Fourier-frame algebra for actual normalized coherent SU(2) rays.
The complex root existence and the realified Fourier column identity are
applied from the circle geometry in the companion proof. The boost
minimizer and the true compact transfer remain analytic ingredients. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false

section RootSum
variable {L : Type} [Field L]

def cyclicSum (z : L) : Nat → L
  | 0 => 0
  | n+1 => cyclicSum z n+z^n

theorem cyclicSum_telescopes (z : L) (n : Nat) :
    (1-z)*cyclicSum z n=1-z^n := by
  induction n with
  | zero => simp only [cyclicSum,Semiring.pow_zero]; grind only
  | succ n ih =>
    simp only [cyclicSum,Semiring.pow_succ]
    calc
      (1-z)*(cyclicSum z n+z^n) =
          (1-z)*cyclicSum z n+(1-z)*z^n := by grind only
      _ = (1-z^n)+(1-z)*z^n := by rw [ih]
      _ = 1-z^n*z := by grind only

/-- Off-diagonal discrete character cancellation; the root of unity
condition is the exact harmonic input, not a numerical angle sample. -/
theorem cyclic_character_zero (z : L) (n : Nat) (hz : z≠1)
    (hroot : z^n=1) : cyclicSum z n=0 := by
  have h:=cyclicSum_telescopes z n
  rw [hroot] at h
  have hne : 1-z≠0 := by grind only
  have H : (1-z)*cyclicSum z n=0 := by grind only
  have he : (1-z)⁻¹*(1-z)=1 := Field.inv_mul_cancel hne
  calc
    cyclicSum z n=(1-z)⁻¹*((1-z)*cyclicSum z n) := by grind only
    _=0 := by rw [H]; grind only

end RootSum

section Frame
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem sumF_single_value {n : Nat} (j : Fin n) (a : K) :
    sumF n (fun i=>if i=j then a else 0)=a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k=>?_) j
    · simp only [sumF,Fin.succ_ne_zero,ite_false,ite_true,sumF_zero]
      grind only
    · have he : (0 : Fin (n+1))≠k.succ := Ne.symm (Fin.succ_ne_zero k)
      simp only [sumF,he,ite_false,Fin.succ_inj]
      rw [ih]
      grind only

/-- An orthonormal realified character matrix has the exact Gram
identity. This accounts for arbitrary superpositions, not just tested rows. -/
theorem gram_of_orthonormal_columns {m n : Nat} (A : Fin m→Fin n→K)
    (hA : ∀i j, sumF m (fun k=>A k i*A k j)=if i=j then 1 else 0)
    (x : Fin n→K) : gramOp A x=x := by
  funext i
  unfold gramOp adjoint analysis dotF
  have h1 : sumF m (fun j=>A j i*sumF n (fun k=>A j k*x k)) =
      sumF m (fun j=>sumF n (fun k=>A j i*(A j k*x k))) := by
    apply congrArg (sumF m)
    funext j
    exact (sumF_mul_left n _ _).symm
  rw [h1,sumF_swap]
  have h2 : (fun k=>sumF m (fun j=>A j i*(A j k*x k))) =
      (fun k=>sumF m (fun j=>A j i*A j k)*x k) := by
    funext k
    rw [←sumF_mul_right]
    apply congrArg (sumF m)
    funext j
    grind only
  rw [h2]
  have h3 : (fun k=>sumF m (fun j=>A j i*A j k)*x k)=
      (fun k=>if k=i then x i else 0) := by
    funext k
    rw [hA]
    by_cases e : i=k
    · subst k; simp only [ite_true,Semiring.one_mul]
    · have e' : k≠i := Ne.symm e
      simp only [e,e',ite_false,Semiring.zero_mul]
  rw [h3,sumF_single_value]

theorem character_parseval {m n : Nat} (U : Fin m→Fin n→K)
    (hU : ∀i j,sumF m (fun k=>U k i*U k j)=if i=j then 1 else 0)
    (x : Fin n→K) : normSq (analysis U x)=normSq x := by
  rw [←gram_energy,gram_of_orthonormal_columns U hU,dot_self]

def scaledColumns {m n : Nat} (U : Fin m→Fin n→K) (d : Fin n→K) :
    Fin m→Fin n→K := fun i j=>U i j*d j

theorem scaled_analysis {m n : Nat} (U : Fin m→Fin n→K) (d x : Fin n→K) :
    analysis (scaledColumns U d) x=analysis U (fun j=>d j*x j) := by
  funext i
  unfold analysis dotF scaledColumns
  apply congrArg (sumF n)
  funext j
  grind only

/-- Exact diagonal frame energy with arbitrary physical spin-coherent
heights. In the physical Fourier orbit, d_j^2 is the binomial weight. -/
theorem orbit_diagonal_energy {m n : Nat} (U : Fin m→Fin n→K)
    (hU : ∀i j,sumF m (fun k=>U k i*U k j)=if i=j then 1 else 0)
    (d x : Fin n→K) :
    normSq (analysis (scaledColumns U d) x)=sumF n (fun j=>(d j)^2*(x j)^2) := by
  rw [scaled_analysis,character_parseval U hU]
  unfold normSq
  apply congrArg (sumF n)
  funext j
  grind only

theorem orbit_uniform_floor {m n : Nat} (U : Fin m→Fin n→K)
    (hU : ∀i j,sumF m (fun k=>U k i*U k j)=if i=j then 1 else 0)
    (d x : Fin n→K) (c : K) (h : ∀j,c≤(d j)^2) :
    c*normSq x≤normSq (analysis (scaledColumns U d) x) := by
  rw [orbit_diagonal_energy U hU]
  unfold normSq
  rw [←sumF_mul_left]
  apply sumF_mono
  intro j
  exact OrderedRing.mul_le_mul_of_nonneg_right (h j) OrderedRing.sq_nonneg

/-- Products of local frame floors survive arbitrary tensors; these
are true vector energy inequalities, not an assumption of separability. -/
theorem tensor_frame_floor {p q m n : Nat}
    (A : Fin p→Fin m→K) (B : Fin q→Fin n→K) (a b : K) (ha : 0≤a)
    (hA : ∀x,a*normSq x≤normSq (analysis A x))
    (hB : ∀y,b*normSq y≤normSq (analysis B y))
    (x : Fin m→Fin n→K) :
    a*b*sumF m (fun i=>normSq (x i))≤tensorEnergy A B x := by
  have h1 : a*sumF m (fun i=>normSq (analysis B (x i)))≤tensorEnergy A B x := by
    unfold tensorEnergy normSq tensorAnalysis
    rw [sumF_swap p q, sumF_swap m q, ←sumF_mul_left]
    apply sumF_mono
    intro j
    exact hA (fun i=>analysis B (x i) j)
  have h2 : b*sumF m (fun i=>normSq (x i))≤sumF m (fun i=>normSq (analysis B (x i))) := by
    rw [←sumF_mul_left]
    exact sumF_mono m _ _ (fun i=>hB (x i))
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 ha
  exact IsPreorder.le_trans _ _ _ (by simpa only [Semiring.mul_assoc] using h3) h1

/-- Radius powers are monotone in the exponent for a true
normalized coherent phase-circle radius at most one. -/
theorem radius_power_nonneg (r : K) (h : 0≤r) (n : Nat) : 0≤r^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih h

theorem radius_power_step (r : K) (h0 : 0≤r) (h1 : r≤1) (n : Nat) :
    r^(n+1)≤r^n := by
  rw [Semiring.pow_succ]
  have h:=OrderedRing.mul_le_mul_of_nonneg_left h1 (radius_power_nonneg r h0 n)
  simpa only [Semiring.mul_one] using h

theorem radius_power_order (r : K) (h0 : 0≤r) (h1 : r≤1)
    (a b : Nat) (hab : a≤b) : r^b≤r^a := by
  induction b with
  | zero => have e:a=0 := by omega
            rw [e]
            exact IsPreorder.le_refl _
  | succ b ih =>
    by_cases e:a=b+1
    · rw [e]
      exact IsPreorder.le_refl _
    · have h : a≤b := by omega
      exact IsPreorder.le_trans _ _ _ (radius_power_step r h0 h1 b) (ih h)

/-- The exact binomial weight c_k s^k/(1+s)^N is bounded below
by s^N/(1+s)^N, for s=r^2. The binomial coefficient is supplied as
its actual nonnegative real scalar, at least one for 0<=k<=N. -/
theorem coherent_circle_weight_floor (s b d : K)
    (hs : 0≤s) (hs1 : s≤1) (hb : 1≤b) (hd : 0≤d)
    (k N : Nat) (hk : k≤N) :
    s^N*d≤b*s^k*d := by
  have a:=radius_power_order s hs hs1 k N hk
  have h:=OrderedRing.mul_le_mul_of_nonneg_right hb (radius_power_nonneg s hs k)
  have h' : s^k≤b*s^k := by simpa only [Semiring.one_mul] using h
  exact OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ a h') hd

/-- Projection followed by normalization strengthens every local
frame on the invariant subspace. The scalar w is the squared norm
of the physical projected raw coherent ray. -/
theorem normalized_projection_floor {m n : Nat}
    (A B : Fin m→Fin n→K) (w : Fin m→K) (c : K)
    (hA : ∀x,c*normSq x≤normSq (analysis A x))
    (hw : ∀i,0≤w i ∧ w i≤1)
    (h : ∀x i,(analysis A x i)^2=w i*(analysis B x i)^2)
    (x : Fin n→K) :
    c*normSq x≤normSq (analysis B x) := by
  apply IsPreorder.le_trans _ _ _ (hA x)
  unfold normSq
  apply sumF_mono
  intro i
  rw [h]
  have e:=OrderedRing.mul_le_mul_of_nonneg_right (hw i).2
    (OrderedRing.sq_nonneg (a:=analysis B x i))
  simpa only [Semiring.one_mul] using e

/-- Frame lower compressed to a subspace by an isometric analysis
of its inclusion, permitting the actual gauge-invariant cap tags. -/
theorem isometric_subspace_floor {p m n : Nat}
    (A : Fin p→Fin m→K) (B : Fin m→Fin n→K) (c : K)
    (hA : ∀x,c*normSq x≤normSq (analysis A x))
    (hB : ∀x,normSq (analysis B x)=normSq x)
    (x : Fin n→K) :
    c*normSq x≤normSq (analysis (composeRows A B) x) := by
  rw [compose_analysis,←hB x]
  exact hA _

/-- Even depths and even/adjacent-depth averages of the actual
self-adjoint contraction have nonnegative spectral multipliers.
The +1 top multiplier is exactly one, including degeneracies. -/
theorem even_adjacent_multiplier (lambda : K) (k : Nat) (hl : -1≤lambda) :
    0≤(lambda^k)^2*(1+lambda)/2 := by
  have h1:0≤lambda+1 := by grind
  have h2:0≤1+lambda := by grind
  have h3:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=lambda^k)) h2
  have h4:0<(2:K) := by grind
  have h5:0≤(2:K)⁻¹:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr h4)
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg h3 h5

theorem even_adjacent_at_top (k : Nat) :
    ((1:K)^k)^2*(1+1)/2=1 := by
  have h : (1:K)^k=1 := by induction k with
    | zero => simp only [Semiring.pow_zero]
    | succ n ih => rw [Semiring.pow_succ,ih,Semiring.one_mul]
  rw [h]
  have hn:(2:K)≠0 := by grind
  have e:(2:K)*(2:K)⁻¹=1 := Field.mul_inv_cancel hn
  rw [Field.div_eq_mul_inv]
  grind only

/-- Spectral weights for an arbitrary finite expansion; no positivity
of the unmarked transfer itself is assumed. -/
theorem every_even_depth_overlap [DecidableEq K] {n : Nat}
    (p : Fin n→K) (l : Fin n→K) (hp : ∀i,0≤p i)
    (hl : ∀i,-1≤l i)
    (k : Nat) :
    sumF n (fun i=>if l i=1 then p i else 0)≤
      sumF n (fun i=>p i*((l i)^k)^2*(1+l i)/2) := by
  apply sumF_mono
  intro i
  by_cases e : l i=1
  · rw [if_pos e,e]
    have h:=even_adjacent_at_top (K:=K) k
    have eq : p i*((1:K)^k)^2*(1+1)/2 =
        p i*(((1:K)^k)^2*(1+1)/2) := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind only
    rw [eq,h,Semiring.mul_one]
    exact IsPreorder.le_refl _
  · rw [if_neg e]
    have h:=OrderedRing.mul_nonneg (hp i) (even_adjacent_multiplier (l i) k (hl i))
    rw [Field.div_eq_mul_inv] at h ⊢
    grind only

/-- The complete local external ensemble provides a gap-free lower
for every even/adjacent unmeasured return, using its actual principal
components as the coefficient vectors. -/
theorem local_frame_depth_return {p m n : Nat}
    (A : Fin m→Fin n→K) (principal : Fin p→Fin n→K) (c : K)
    (hA : ∀x,c*normSq x≤normSq (analysis A x))
    (ret : Fin m→K)
    (hret : ∀i,sumF p (fun j=>(analysis A (principal j) i)^2)≤ret i) :
    c*sumF p (fun j=>normSq (principal j))≤sumF m ret := by
  apply IsPreorder.le_trans _ _ _ (block_overlap_lower A principal c hA)
  unfold sampledOverlap
  exact sumF_mono m _ _ hret

#print axioms coherent_circle_weight_floor
#print axioms cyclic_character_zero
#print axioms orbit_diagonal_energy
#print axioms tensor_frame_floor
#print axioms normalized_projection_floor
#print axioms every_even_depth_overlap
#print axioms local_frame_depth_return
end Frame
end LQG.SpinFoam.PrincipalGramAlgebra

import LQG.SpinFoam.PrincipalGramAlgebra

/- Actual alternating Kraus word: finite Gram eigenvector algebra.
The full compact Kraus/adjoint and volume output proof is analytic. -/
namespace LQG.SpinFoam.AlternatingVolumeKraus
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem analysis_scale {m n : Nat} (A : Fin m→Fin n→K)
    (c : K) (x : Fin n→K) :
    analysis A (fun i => c*x i) = (fun i => c*analysis A x i) := by
  funext i
  unfold analysis dotF
  have e : (fun j => A i j*(c*x j))=(fun j => c*(A i j*x j)) :=
    by funext j; grind only
  rw [e,sumF_mul_left]

theorem adjoint_scale {m n : Nat} (A : Fin m→Fin n→K)
    (c : K) (x : Fin m→K) :
    adjoint A (fun i => c*x i) = (fun i => c*adjoint A x i) := by
  funext i
  unfold adjoint
  have e : (fun j => A j i*(c*x j))=(fun j => c*(A j i*x j)) :=
    by funext j; grind only
  rw [e,sumF_mul_left]

theorem gram_scale {m n : Nat} (A : Fin m→Fin n→K)
    (c : K) (x : Fin n→K) :
    gramOp A (fun i => c*x i) = (fun i => c*gramOp A x i) := by
  unfold gramOp
  rw [analysis_scale,adjoint_scale]

def gramIter {m n : Nat} (A : Fin m→Fin n→K) :
    Nat → (Fin n→K) → (Fin n→K)
  | 0,x => x
  | k+1,x => gramOp A (gramIter A k x)

/-- The actual alternating word has no intermediate vector
projection: a Gram eigenvector is chosen only at its input. -/
theorem gram_iter_eigen {m n : Nat} (A : Fin m→Fin n→K)
    (mu : K) (x : Fin n→K)
    (he : gramOp A x = fun i => mu*x i) (k : Nat) :
    gramIter A k x = (fun i => mu^k*x i) := by
  induction k with
  | zero =>
      simp only [gramIter]
      funext i
      grind
  | succ k ih =>
      rw [gramIter,ih,gram_scale,he]
      funext i
      grind

theorem word_overlap {m n : Nat} (A : Fin m→Fin n→K)
    (mu : K) (x : Fin n→K) (y : Fin m→K)
    (he : gramOp A x = fun i => mu*x i) (k : Nat) :
    dotF y (analysis A (gramIter A k x)) =
      mu^k * dotF y (analysis A x) := by
  rw [gram_iter_eigen A mu x he k,analysis_scale]
  unfold dotF
  have e : (fun i => y i*(mu^k*analysis A x i))=
      (fun i => mu^k*(y i*analysis A x i)) := by
    funext i
    grind only
  rw [e,sumF_mul_left]


theorem local_pow_nonneg (a : K) (ha : 0≤a) (k : Nat) :
    0≤a^k := by
  induction k with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ k ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_nonneg ih ha

theorem local_pow_mono (a b : K) (ha : 0≤a) (h : a≤b) (k : Nat) :
    a^k≤b^k := by
  have hb : 0≤b := by grind
  induction k with
  | zero => simp only [Semiring.pow_zero]; exact IsPreorder.le_refl _
  | succ k ih =>
      rw [Semiring.pow_succ,Semiring.pow_succ]
      have h1:=OrderedRing.mul_le_mul_of_nonneg_right ih ha
      have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (local_pow_nonneg b hb k)
      exact IsPreorder.le_trans _ _ _ h1 h2

/-- Positive spectral source weights cannot cancel in any alternating
Gram power. This is the finite spectral moment nucleus of the true
high-singular-window volume source. -/
theorem window_moment {n : Nat} (l w : Fin n→K) (eta : K)
    (he : 0≤eta) (hl : ∀i,eta≤l i) (hw : ∀i,0≤w i) (k : Nat) :
    eta^k*sumF n w ≤ sumF n (fun i=>(l i)^k*w i) := by
  rw [←sumF_mul_left]
  apply sumF_mono
  intro i
  exact OrderedRing.mul_le_mul_of_nonneg_right (local_pow_mono eta (l i) he (hl i) k) (hw i)

#print axioms window_moment

#print axioms gram_iter_eigen
#print axioms word_overlap
end LQG.SpinFoam.AlternatingVolumeKraus

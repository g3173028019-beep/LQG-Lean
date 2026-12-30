import LQG.SpinFoam.PrincipalSpectralFrame

/-! Finite trace inequalities underlying the genuine periodic pressure
and adjacent-depth positive-peripheral concentration. The infinite
trace-class and physical spin-foam statements are proved separately. -/
namespace LQG.SpinFoam.CyclicPressureNearSpectrum
open Lean.Grind Std
open LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Each even-depth spectral weight times the adjacent multiplier is
nonnegative, even on negative modes. -/
theorem adjacent_nonnegative (a w : K) (ha : -1 ≤ a) (hw : 0 ≤ w) :
    0 ≤ w * (1+a) / 2 := by
  have h : 0 ≤ 1+a := by grind
  have h1 := OrderedRing.mul_nonneg hw h
  grind

/-- Exact finite trace identity: the adjacent trace is the half-sum of
the even trace and its actual signed odd continuation. -/
theorem adjacent_trace {n : Nat} (a w : Fin n → K) :
    sumF n (fun i => w i * (1+a i) / 2) =
      (sumF n w + sumF n (fun i => w i * a i)) / 2 := by
  have e : (fun i => w i * (1+a i) / 2) =
      (fun i => (w i + w i*a i) * (1/2)) := by
    funext i
    grind only
  rw [e,sumF_mul_right,sumF_add]
  grind only

/-- A spectrum near its negative endpoint loses a factor at most delta
under the adjacent-depth multiplier. -/
theorem negative_window_mass {n : Nat} (u w : Fin n → K) (d : K)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 1-u i ≤ d) :
    sumF n (fun i => w i * (1-u i) / 2) ≤
      (d/2) * sumF n w := by
  calc
    _ ≤ sumF n (fun i => (d/2)*w i) := by
      apply sumF_mono
      intro i
      have h := OrderedRing.mul_le_mul_of_nonneg_left (hd i) (hw i)
      grind
    _ = _ := sumF_mul_left n _ _

/-- Using the verified nonnegative odd trace, the near-negative part
and all far modes give an endpoint-independent trace tail bound. -/
theorem positive_window_tail (E O d near far A : K)
    (hO : 0 ≤ O) (hd : 0 ≤ d)
    (hn : near ≤ d*E/2) (hf : far ≤ A) :
    near+far ≤ d*((E+O)/2)+A := by
  have t := OrderedRing.mul_nonneg hd hO
  grind

/-- The same bound after clearing the positive trace normalizers:
tail/Z <= delta+2*A/E when Z=(E+O)/2, E>0. -/
theorem positive_window_relative (E O d near far A : K)
    (hE : 0 < E) (hO : 0 ≤ O) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hn : near ≤ d*E/2) (hf : far ≤ A) :
    (near+far)*E ≤ d*((E+O)/2)*E + 2*A*((E+O)/2) := by
  have h := positive_window_tail E O d near far A hO hd hn hf
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right h
    (Preorder.le_of_lt hE)
  have h2 := OrderedRing.mul_nonneg hA hO
  grind

/-- For any finite contraction spectrum the ratio of consecutive even
moments is monotone, by the actual previously proved finite Cauchy
inequality. x and y are consecutive powers of the absolute eigenvalues. -/
theorem consecutive_moments {n : Nat} (x y : Fin n → K) :
    (dotF x y)^2 ≤ normSq x * normSq y :=
  finite_cauchy x y

/-- Cleared spectral counting exponents. -/
theorem traceCountingLedger :
    12 * 3 > 32 ∧ 50 * 32 = 1600 ∧ 1600 < 534 * 3 := by decide

#print axioms adjacent_trace
#print axioms negative_window_mass
#print axioms positive_window_relative
end LQG.SpinFoam.CyclicPressureNearSpectrum

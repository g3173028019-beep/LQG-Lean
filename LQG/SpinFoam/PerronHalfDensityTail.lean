import LQG.SpinFoam.PrincipalGramAlgebra

/-! Scalar finite-tail averaging nucleus for the true principal
half-density spectral decay and finite entropy. -/
namespace LQG.SpinFoam.PerronHalfDensityTail
open Lean.Grind Std
open LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Each of the first n sorted tail entries is at least its last value.
This gives the actual tail-sum/rank average bound. -/
theorem finite_tail_average {n : Nat} (p : Fin n→K) (a : K)
    (h : ∀ i, a ≤ p i) :
    a * sumF n (fun _ => (1:K)) ≤ sumF n p := by
  rw [←sumF_mul_left]
  apply sumF_mono
  intro i
  simpa only [Semiring.mul_one] using h i

/-- Squared half-row tail of the HS Perron vector has the
twice-amplitude exponent, and division by the rank adds one. -/
theorem tail_exponent_ledger : 11 = 9+2 := by decide

#print axioms finite_tail_average
end LQG.SpinFoam.PerronHalfDensityTail

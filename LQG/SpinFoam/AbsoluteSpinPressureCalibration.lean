import Std.Tactic

/-! Cleared heterogeneous spin rank-budget identities, and the scalar
bounds underlying a completely positive half-pressure calibration. -/
namespace LQG.SpinFoam.AbsoluteSpinPressureCalibration
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- A fixed h sector pays only its invariant rank A, not also an
artificial relative slice baseline. -/
theorem absolute_rank_tail (A L B : K) (h : A+L=B) :
    A/8+L/9 = A/72+B/9 := by grind

theorem second_rank_tail (A L B : K) (h : A+L=B) :
    (29/192)*A+(3/32)*L = (11/192)*A+(3/32)*B := by grind

/-- If diagonal half calibrations w_i,w_j are bounded by W, then the
squared bound on the corresponding mixed pressure is bounded by W². -/
theorem bounded_mixed_square (x y W z : K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x≤W) (hY : y≤W)
    (hz : z^2 ≤ x*y) :
    z^2 ≤ W^2 := by
  have hW : 0≤W := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hX hy
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hY hW
  grind

theorem effectiveTraceExponent : 9 * 143 = 429 * 3 := by decide
theorem traceBudgetLedger : 477 * 5 > 229 + 429 * 5 + 5 := by decide

#print axioms absolute_rank_tail
#print axioms bounded_mixed_square
end LQG.SpinFoam.AbsoluteSpinPressureCalibration

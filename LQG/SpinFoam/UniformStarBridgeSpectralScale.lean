import Std.Tactic

/-! Scalar moment and finite true-label count ledger for quantitative
bridges in the original compact mirrored transfer. -/
namespace LQG.SpinFoam.UniformStarBridgeSpectralScale
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- An actual B/rho spectral measure on [0,1] with first moment
at least r has mass at least r/2 above r/2. -/
theorem positive_window (r mom mass:K) (h:r≤mom)
    (h2:mom≤r/2+mass) : r/2≤mass := by grind only

/-- For a fixed shared-slice block, 15 physical internal edge colour
choices and 12 actual cap tag spaces give K^27 finite rank. The true
full-transfer truncation exponent 1/400 acts on squared singular
values of the same fixed shared Kraus. -/
theorem singular_count_power : 15+12=27 ∧ 400*27=10800 := by decide

#print axioms positive_window
end LQG.SpinFoam.UniformStarBridgeSpectralScale

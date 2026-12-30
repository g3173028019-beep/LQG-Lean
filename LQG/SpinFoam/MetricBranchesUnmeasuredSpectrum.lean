import Std.Tactic
/-! A whole unmeasured reflected transfer coefficient gives a positive
spectral interval, not automatically the principal projector. Scalar
bounds used after the genuine CP cone and self-adjoint spectral measure. -/
namespace LQG.SpinFoam.MetricBranchesUnmeasuredSpectrum
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem positive_part_mass (q pop pos neg second:K)
    (hmean:neg≤pos) (hsecond:4*q≤second)
    (hs:second≤pos+neg) (ht:pos≤q+pop) : q≤pop := by grind only

theorem mirrored_count : 2^7=128 ∧ 2^12=4096 := by decide
#print axioms positive_part_mass
end LQG.SpinFoam.MetricBranchesUnmeasuredSpectrum

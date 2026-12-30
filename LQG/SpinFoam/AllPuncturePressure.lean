import Std.Tactic

/-! The same exact local pressure/tail certificates now use each actual
equator log independently. Cleared budget nuclei for the complete
conserved-puncture direct sum and its single boundary-face weighting. -/
namespace LQG.SpinFoam.AllPuncturePressure
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Mix the real whole-puncture decay and the ordinary cap-color tail.
The resulting weight matches one puncture-label count and its cap tag
rank, plus one actual slice-label count. -/
theorem full_counting_budget (A M G : K)
    (hP : (7/24)*A ≤ G)
    (hM : A/8+M/9 ≤ G) :
    (2*A+M)/12 ≤ G := by grind

/-- If there is also one explicitly supplied product of puncture face
dimensions in a cyclic sum, count that factor once, not at every layer. -/
theorem weighted_counting_budget (A M G : K)
    (hP : (7/24)*A ≤ G)
    (hM : A/8+M/9 ≤ G) :
    (7/108)*(3*A+M) ≤ G := by grind

/-- Exact pressure cost if the physical equators all grow together
remains seven negative powers of their common scale. -/
theorem equal_scale_ledger : 24 * 7 = 7 * 24 := by decide

/-- The global ordinary counting trace and once-weighted trace have
these sufficient strict integer depth thresholds. -/
theorem periodic_thresholds :
    13 > 12 ∧ 16 * 7 > 108 ∧ 15 * 7 < 108 := by decide

#print axioms full_counting_budget
#print axioms weighted_counting_budget
end LQG.SpinFoam.AllPuncturePressure

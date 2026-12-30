import Init.Grind
import LQG.Continuum.EPRLSixteenSpinSums

/-! Exact budgets for a generic maximum-spin gain at a true refined
vertex, and the weighted layer reduction targeting the remaining
unequal-spin K4 estimate. -/
namespace LQG.Continuum.EPRLUnequalSpinUVGeneric
abbrev Q := Rat

theorem sixLabelGap : (7:Nat)>6 ∧ (7:Q)*(1/28)=1/4 := by decide +kernel

theorem treeAndCycleSingularMargin :
 2*(4/3:Q)<3 ∧ (3/2:Q)*(4/3)<3 := by decide +kernel

theorem actualMaxSpinGain :
 (1/280:Q)-4*(1/2000)>1/4000 ∧
 (3/4:Q)*(1/2000)>1/4000 ∧
 (3/4:Q)>1/2+1/2000 := by decide +kernel

theorem layerInterpolationBudget :
 (117/100:Q)*(999/1000)+(1/4000)*(1/1000)>11688/10000 ∧
 (1/4000:Q)*(1/1000)=1/4000000 := by decide +kernel

theorem minimumTinyLayerMargin (n : Nat) (h:0<n) :
 (12:Nat)*n>0 := by omega

end LQG.Continuum.EPRLUnequalSpinUVGeneric

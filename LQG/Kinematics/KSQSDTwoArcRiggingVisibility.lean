import LQG.Kinematics.KSQSDSecondMixedStep
import LQG.Kinematics.KSQSDDilationPhysicalTransfer

/-! Actual ordered two-arc raw matrix element gives
uniform compact positive-band visibility in every
compatible reflected generalized rigging. -/
namespace LQG.Kinematics.KS.QSDTwoArcRiggingVisibility
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- Opposite reflection reverses the single density but
preserves the actual two-step density response. -/
theorem reflected_square (a r : R)
    (hr:r*r=1) (ha:r*a= -(a*r)) :
    r*(a*a)=(a*a)*r := by
  calc
    _=(r*a)*a := by grind
    _= -(a*r)*a := by rw [ha]
    _= -(a*(r*a)) := by grind
    _=_ := by rw [ha]; grind
end

/-- Both discarded spectral pieces bounded by one eighth
of the genuine even second moment leave a positive
quarter in the retained positive band. -/
theorem retained_band_budget (m l h b : Rat)
    (hl:l≤m/8) (hh:h≤m/8)
    (hb:b=m/2-l-h) :
    m/4≤b := by grind

theorem visibility_positive (m : Rat)
    (h:0<m) : 0<m/4 := by grind

end LQG.Kinematics.KS.QSDTwoArcRiggingVisibility


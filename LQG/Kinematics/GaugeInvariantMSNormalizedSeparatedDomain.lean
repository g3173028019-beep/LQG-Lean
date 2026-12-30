import Lean
import Std

namespace LQG.Kinematics.GaugeInvariantMSNormalizedSeparatedDomain

/-- Actual coefficients of the phi² weak row after the source normalization:
    d₂ κ / base = 18; d₁ / base = 19; base μ /(m²/l₀)=1;
    d₃ d₄ /(m²/l₀)=2.  The asymptotic inverse-volume factor is one. -/
theorem normalized_phi2_coefficient :
    (2 * ((32 : Rat) * 9 / 16) - 19) * (4 / 3) * (3 / 4)
        - (3 / 4) * (8 / 3) = 15 := by grind

#print axioms normalized_phi2_coefficient

end LQG.Kinematics.GaugeInvariantMSNormalizedSeparatedDomain

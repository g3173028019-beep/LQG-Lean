import Std

/-! Finite exact algebra for the true near-extremal nonminimal-scalar
negative-index asymptotics of the KSW effective vacuum exterior.
Analytical logarithmic-region bracketing in sibling note. -/
namespace LQG.Phenomenology.KSWNearExtremalScalarModeCount
open Std Lean.Grind

-- alpha(H)=H³(2-H), H=3/2+d, has quadratic extremal splitting.
theorem horizon_split_polynomial (d : Rat) :
    (27:Rat)/16-(3/2+d)^3*(2-(3/2+d)) =
      9*d*d/2+4*d^3+d^4 := by grind

-- Exact radial p'=2H−2−2alpha/H³=4delta at horizon.
theorem true_horizon_slope (H d ax : Rat)
    (hh:H=3/2+d) (ha:ax=2-H) :
    2*H-2-2*ax=4*d := by grind

-- Physical radial simple-to-double horizon lower bound model.
theorem scaled_near_horizon_factor (d s z : Rat)
    (h:s=d*z) : 4*d*(s-d)+(s-d)^2=
      d*d*(4*(z-1)+(z-1)^2) := by grind

-- Logarithmic throat kinetic energy after integrating the cross term.
theorem log_throat_kinetic_coefficient (B : Rat) :
    2*(1/2)^2+B=1/2+B := by grind

theorem log_throat_count_coefficient (xi l : Rat) :
    -(1/2+l*(l+1)-2*xi)/2 =
      xi-(1/4+l*(l+1)/2) := by grind

theorem throat_supercritical (xi l : Rat)
    (h:1/4+l*(l+1)/2<xi) :
    0< -(1/2+l*(l+1)-2*xi)/2 := by grind

-- Fixed cut splits alter the negative index by at most their codimension
-- (the actual min-max argument is analytic); count scale factor below.
theorem log_scale_relation (L a b : Rat) (h:L=2*a+b) :
    L-2*a=b := by grind

end LQG.Phenomenology.KSWNearExtremalScalarModeCount
#print axioms LQG.Phenomenology.KSWNearExtremalScalarModeCount.horizon_split_polynomial
#print axioms LQG.Phenomenology.KSWNearExtremalScalarModeCount.log_throat_count_coefficient
#print axioms LQG.Phenomenology.KSWNearExtremalScalarModeCount.throat_supercritical

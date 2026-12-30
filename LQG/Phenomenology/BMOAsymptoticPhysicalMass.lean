import Std
/-! Finite rational relations for asymptotic mass and actual null
defocusing of the original BMO continuum metric. -/
namespace LQG.Phenomenology.BMOAsymptoticPhysicalMass
open Std Lean.Grind

theorem weak_lensing_mass_relation (rS a G : Rat) (hG : G≠0) :
    (rS+2*a)+rS=2*(rS+a) := by grind

theorem metric_first_order_product (rS a z : Rat) :
    (1+rS*z)*(1+2*a*z) =
    1+(rS+2*a)*z+2*rS*a*z*z := by grind

theorem turning_point_ratio (u : Rat) :
    1-u^3=(1-u)*(1+u+u*u) ∧
    1-u*u=(1-u)*(1+u) ∧
    u*(1+u)+1=1+u+u*u := by grind

theorem radial_defocusing_identity (x A S c : Rat)
    (hs:S*S=x*x+c*c) :
    S*(S+A)-x*x=c*c+A*S := by grind

theorem optical_mass_midpoint (rS a : Rat) :
    ((rS+2*a)+rS)/2=rS+a := by grind

end LQG.Phenomenology.BMOAsymptoticPhysicalMass
#print axioms LQG.Phenomenology.BMOAsymptoticPhysicalMass.turning_point_ratio

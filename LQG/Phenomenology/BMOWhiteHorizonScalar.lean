import Std

/-! Finite algebra for the original Benitez-Mato-Olmedo charged
effective geometry and two-sided scalar transfer. Analytic exterior
Jost and interior regularity conclusions are in the paired note. -/
namespace LQG.Phenomenology.BMOWhiteHorizonScalar
open Std Lean.Grind

theorem RN_factor (r rS q rp rm : Rat)
    (hS:rS=rp+rm) (hq:q=rp*rm) :
    r*r-rS*r+q=(r-rp)*(r-rm) := by grind

theorem horizon_derivative (rS q rp rm : Rat)
    (hS:rS=rp+rm) (hq:q=rp*rm) :
    rS*rp-2*q=rp*(rp-rm) := by grind

theorem radial_monotone_numerator (x c S a : Rat)
    (hs:S*S=x*x+c*c) :
    S*(S+a)-x*x=c*c+a*S := by grind

theorem asymptotic_radial_product (z rS a : Rat) :
    (1-rS*z)*(1-a*z)=1-(rS+a)*z+rS*a*z*z := by grind

theorem diagonal_factor (F A J : Rat) :
    -(F*A*A)-(A*A*J*J)= -A*A*(F+J*J) := by grind

theorem zero_total_log_transfer (x : Rat) :
    x-x=0 := by grind

end LQG.Phenomenology.BMOWhiteHorizonScalar
#print axioms LQG.Phenomenology.BMOWhiteHorizonScalar.horizon_derivative

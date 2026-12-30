import Init.Grind
/-! Numerator in the physical fold criterion and the two-stationary-
action caustic normal form on the same four-dimensional boundary. -/
namespace LQG.Continuum.ReggeKillingVacuumFold
open Lean Grind
theorem fold_ratio_derivative (x : Rat) :
 (3+3*x^2)*(x^4+8*x^2+3)-(3*x+x^3)*(4*x^3+16*x)=
 9-15*x^2-x^4-x^6 := by grind
theorem unique_fold_sign (y : Rat) (hy : 0≤y) (h : 3*y≤1) :
 0<9-15*y-y^2-y^3 := by
 have nn : 0≤1-y := by grind
 have aa:=OrderedRing.mul_nonneg hy nn
 have bb:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=y) : 0≤y^2) nn
 grind
theorem two_roots_action_split (a b d t : Rat) (h : b*d^2=2*a*t) :
 -2*a*t*d+b*d^3/3= -4*a*t*d/3 := by grind
#print axioms unique_fold_sign
end LQG.Continuum.ReggeKillingVacuumFold

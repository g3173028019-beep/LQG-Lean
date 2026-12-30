import Init.Grind
/-! Reflection-odd difference of quadratic boundary works with two
affine-compatibility normals has identically vanishing Hessian. -/
namespace LQG.Continuum.ReggeGowdyFlip
theorem normal_quadratic_even (a b c x y : Rat) :
 a*(-x)^2+b*(-x)*(-y)+c*(-y)^2=a*x^2+b*x*y+c*y^2 := by grind
theorem flip_two_jet (a b c x y : Rat)
 (hk : a*(-x)^2+b*(-x)*(-y)+c*(-y)^2=
       -(a*x^2+b*x*y+c*y^2)) :
 a*x^2+b*x*y+c*y^2=0 := by grind
theorem first_projected_unit (s c : Rat) (h : s ≠ 0) :
 (s/s)*c=c := by grind
#print axioms flip_two_jet
end LQG.Continuum.ReggeGowdyFlip

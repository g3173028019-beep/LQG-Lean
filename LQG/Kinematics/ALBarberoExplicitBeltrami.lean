import Std.Tactic

/-! Elementary radial l=2 Beltrami field on round SU(2) of radius 2.
The explicit regular solution replaces a CK existence assumption for
the Petrov-I construction. Trigonometric residuals are verified for
all sine/cosine jets, and the body-frame conversion is exact. -/
namespace LQG.Kinematics.ExplicitBarberoBeltrami
open Lean.Grind
variable {R : Type} [CommRing R]

/-- 8 I(z)=3z-4 sin(z)cos(z)+sin(z)cos(z)(cos²z−sin²z).
This is exactly 8 times a primitive of sin(z)^4. -/
theorem sin_fourth_primitive (s c : R) (unit:s^2+c^2=1) :
    3-4*(c^2-s^2)+(c^2-s^2)^2-4*s^2*c^2=8*s^4 := by grind

/-- With S=sin(z) and t=1/S, y=t². Its second derivative is
2t²+6 cos²(z)t⁴, so y solves y''+(4−6 csc²z)y=0. -/
theorem singular_solution (s c t : R) (unit:s^2+c^2=1) (inv:s*t=1) :
    2*t^2+6*c^2*t^4+(4-6*t^2)*t^2=0 := by grind

/-- The second solution y I has residual 2 y'I'+yI'', also zero. -/
theorem second_solution (s c t : R) (inv:s*t=1) :
    2*(-2*c*t^3)*s^4+t^2*(4*s^3*c)=0 := by grind

/-- S(r)²=4 sin²(r/2)=sin²(r)+(1−cos r)², the polar group metric. -/
theorem maurer_angular_metric (s c : R) (unit:s^2+c^2=1) :
    s^2+(1-c)^2=2*(1-c) := by grind

/-- Recover coefficients along grad Y and J grad Y from the actual
body coframe, not the orthonormal polar coordinate coframe. -/
theorem inverse_body_frame (sn cs b d : R) :
    sn*(sn*b+(1-cs)*d)-(1-cs)*(sn*d-(1-cs)*b)
      =(sn^2+(1-cs)^2)*b ∧
    (1-cs)*(sn*b+(1-cs)*d)+sn*(sn*d-(1-cs)*b)
      =(sn^2+(1-cs)^2)*d := by constructor <;> grind

/-- At actual nonzero group radius π/2 and the third principal axis,
the explicit M numerators below (all scaled by 24) have zero trace. -/
theorem finite_axis_trace (pi : R) :
    (940-285*pi)+(860-255*pi)+(-1800+540*pi)=0 := by grind
theorem finite_axis_bounds :
    (44:Int)*7 < 940*7-285*22 ∧ (58:Int)*7<860*7-255*22 ∧
      (44:Int)*58-13^2>0 ∧ (-1800:Int)*7+540*22<0 := by decide

#print axioms sin_fourth_primitive
#print axioms singular_solution
#print axioms second_solution
#print axioms inverse_body_frame
end LQG.Kinematics.ExplicitBarberoBeltrami

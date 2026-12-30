import Std.Tactic

/-! Physical cubic area/volume scalar stiffness and the exact
quadratic pair/number split used for joint AL-geometry matter control. -/
namespace LQG.Kinematics.KS.GlobalALScalarMatter
open Lean.Grind
variable {R : Type} [CommRing R]
def area (h b c : R) := h^2*b*c
def vol (h a b c : R) := h^3*a*b*c

/-- A_i²/V is the physical link gradient coefficient h a_j a_k/a_i.
No inverse-volume substitution by a coordinate number is needed. -/
theorem actual_stiffness (h a b c : R) :
    a*(area h b c)^2=vol h a b c*(h*b*c) := by
  simp only [area,vol]
  grind only

/-- The coefficient of the two normal-ordered number terms is
M_q+M_p and that of the pair terms M_q−M_p, with overall 1/4
and the scalar CCR constant handled in the operator calculation. -/
theorem quadratic_split (Mq Mp x y : R) :
    Mq*(x+y)^2-Mp*(x-y)^2 =
      (Mq-Mp)*(x^2+y^2)+2*(Mq+Mp)*x*y := by
  grind only

/-- Relative kinetic and gradient corrections add rather than
cancel in the uniform number/pair norm bound. -/
theorem perturbation_split (a b c d : R) :
    (a+b)*(c+d)+(a-b)*(c-d)=2*(a*c+b*d) := by
  grind only

end LQG.Kinematics.KS.GlobalALScalarMatter

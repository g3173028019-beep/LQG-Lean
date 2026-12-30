import Std
namespace LQG.Phenomenology.ThiemannAllAngleEllipticTransmute
open Std Lean.Grind
def lowR4 (d g z : Rat) :=
  1-4*d-g-2*(g+3)*d*z-2*z^2+2*d*(1+g)*z^3+(1+g)*z^4
def lowRp4 (d g z : Rat) :=
  -2*(g+3)*d-4*z+6*d*(1+g)*z^2+4*(1+g)*z^3

theorem low_primitive (d g z : Rat) :
  (1-z^2)*lowRp4 d g z-2*d*lowR4 d g z =
  8*d^2*(1+z)+4*(1-z^2)*(-2*d+((1+g)*d^2-1)*z+
    2*d*(1+g)*z^2+(1+g)*z^3) := by
  unfold lowR4 lowRp4
  grind

theorem actual_wall (d g z : Rat) (hz : (1+g)*z^2=1) :
  -z^2*lowR4 d g z=(1+z)^2*((1-z)^2+2*d*z) := by
  have h : -z^2*lowR4 d g z-(1+z)^2*((1-z)^2+2*d*z) =
    -((1+g)*z^2-1)*(z-1)*(z+1)*(2*d*z+z^2+1) := by unfold lowR4;grind
  rw [hz] at h
  grind

theorem full_source_columns (s d u v e : Rat) :
  (s^2-d^2)^2+d^2*(s^2-d^2)-v*(s^2-d^2)*((s-2)^2-d^2)-
  e*(u*(s^2+s)*((s+2)^2-(s+2))+
     (s^2-s)*(s^2-d^2)+(s^2+s)*(s^2-d^2)) =
  -e*u*s*(s+1)^2*(s+2)+(1-2*e)*s^2*(s^2-d^2)-
  v*(s^2-d^2)*((s-2)^2-d^2) := by grind

theorem three_column_transport (s d l c r bm b bp : Rat)
    (hp : (s+1)^2*bp=(s^2-d^2)*b)
    (hm : ((s-2)^2-d^2)*bm=(s-1)^2*b) :
    l*s*(s+1)^2*(s+2)*bp+c*s^2*(s^2-d^2)*b+
      r*(s^2-d^2)*((s-2)^2-d^2)*bm =
    (l*s*(s+2)+c*s^2+r*(s-1)^2)*((s^2-d^2)*b) := by
  calc
    _ = l*s*(s+2)*((s+1)^2*bp)+c*s^2*((s^2-d^2)*b)+
      r*(s^2-d^2)*(((s-2)^2-d^2)*bm) := by grind
    _ = _ := by rw [hp,hm];grind

theorem resonant_forcing (z e g : Rat) :
    (-e*g)*(-1:Rat)*((-1:Rat)+2)*z=e*g*z := by grind
end LQG.Phenomenology.ThiemannAllAngleEllipticTransmute
#print axioms LQG.Phenomenology.ThiemannAllAngleEllipticTransmute.actual_wall
#print axioms LQG.Phenomenology.ThiemannAllAngleEllipticTransmute.three_column_transport

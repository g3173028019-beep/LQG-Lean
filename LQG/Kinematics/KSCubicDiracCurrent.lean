import Std.Tactic

/-! Eight physical nodes of the centered cubic Dirac Hamiltonian.
The local axial spin and the conserved link current are *different*
bilinear probes even on tests with small total frequency/momentum. -/
namespace LQG.Kinematics.KS.CubicDiracCurrent
open Lean.Grind
variable {R : Type} [CommRing R]
def cube (f : R → R → R → R) : R :=
  f 1 1 1+f 1 1 (-1)+f 1 (-1) 1+f 1 (-1) (-1)+
  f (-1) 1 1+f (-1) 1 (-1)+f (-1) (-1) 1+f (-1) (-1) (-1)
theorem eight_onsite (x y z timelike : R) :
    cube (fun i j k => timelike+(i*x+j*y+k*z)^2)
      =8*(timelike+x^2+y^2+z^2) := by dsimp [cube]; grind
theorem eight_link (x y z timelike : R) :
    cube (fun i j k => timelike+(i*i*x+j*j*y+k*k*z)^2)
      =8*(timelike+(x+y+z)^2) := by dsimp [cube]; grind
/-- Midpoint vertex follows from the exact finite difference of the
true sine symbol, not a postulated continuum Ward identity. -/
theorem finite_ward (u v s c : R) (h:s^2+c^2=1) :
    u*(c^2-s^2)+2*v*s*c-u=2*s*(v*c-u*s) := by grind
/-- Rotationally invariant condition n²=1; quartic leftover is precisely
twice the sum over pairs for an off-axis longitudinal flux. -/
theorem oblique_gap (x y z : R) (h:x^2+y^2+z^2=1) :
    1-(x^4+y^4+z^4)=2*((x*y)^2+(y*z)^2+(z*x)^2) := by
  have hh:=congrArg (fun a : R => a*a) h
  change (x^2+y^2+z^2)*(x^2+y^2+z^2)=1*1 at hh
  grind
/-- At a UV corner the square of the graph Wilson mass in units r_w/h
is four times the square of the number of flipped axes. -/
theorem corner_mass (p q s : R) :
    ((1-(1-2*p))+(1-(1-2*q))+(1-(1-2*s)))^2=4*(p+q+s)^2 := by grind
/-- Symmetric gauge transported cell filter at a corner. It removes
all seven nonprincipal integer ports but is not a local Gauss charge. -/
def mask (x y z : Bool) : Int :=
  (if x then 0 else 2)*(if y then 0 else 2)*(if z then 0 else 2)
theorem mask_only_principal (x y z : Bool) :
    mask x y z=if x || y || z then 0 else 8 := by
  cases x <;> cases y <;> cases z <;> decide
end LQG.Kinematics.KS.CubicDiracCurrent

import Std.Tactic

/-! Quaternionic one-ended vacuum puncture and its first anisotropic
asymptotic multipole. Constants correspond to stereographic projection
of the eight unit quaternions, not prescribed spin-network labels. -/
namespace LQG.Kinematics.KS.QuaternionVacuum
open Lean.Grind
variable {R : Type} [CommRing R]
def r2 (x y z : R) := x^2+y^2+z^2
theorem axial_chord (x y z : R) :
   2*(1+r2 x y z-2*x)=2*((x-1)^2+y^2+z^2) := by dsimp [r2]; grind
theorem north_chord (s : R) : 2*(1+s)-2*(s-1)=4 := by grind
theorem south_chord (s : R) : 2*(1+s)+2*(s-1)=4*s := by grind
theorem laplace_pole (x y z : R) :
   (3*x^2-r2 x y z)+(3*y^2-r2 x y z)+(3*z^2-r2 x y z)=0 := by
  dsimp [r2]; grind
def l2 (x : R) := 3*x^2-1
def l4 (x : R) := 35*x^4-30*x^2+3
theorem quadrupole_zero (x y z : R) (s:x^2+y^2+z^2=1) :
    l2 x+l2 y+l2 z=0 := by dsimp [l2]; grind
theorem octahedral_fourth (x y z : R) (s:x^2+y^2+z^2=1) :
    l4 x+l4 y+l4 z=7*(5*(x^4+y^4+z^4)-3) := by dsimp [l4]; grind
theorem rotated_fourth (c s : R) (unit:c^2+s^2=1) :
    7*(5*(c^4+s^4)-3)-7*(5*1-3) =
    -(70*c^2*s^2) := by grind
theorem actual_probe : (527:Int)^2+336^2=625^2 ∧ (0:Int)<527*336 := by decide
/-- M=2(1+6sqrt(2)), centered, in the unit coordinate normalization.
The seven finite poles consist of one weight 1 and six weights sqrt(2). -/
theorem mass (sqrtTwo : R) :
  2*(1+sqrtTwo+sqrtTwo+sqrtTwo+sqrtTwo+sqrtTwo+sqrtTwo)=2+12*sqrtTwo := by grind
end LQG.Kinematics.KS.QuaternionVacuum

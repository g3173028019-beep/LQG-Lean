import LQG.Canonical.MasterBergerIntrinsicWard
namespace LQG.Canonical.MasterIntrinsicWardFrame
open Lean.Grind Std LQG.Canonical.MasterBergerIntrinsicWard
variable {F : Type} [Field F]
def size (x y z : F) := x^2+y^2+z^2
def probe (b x y z : F) := (x+b*y)^2+(y+b*z)^2+(z+b*x)^2
theorem physical (a b : F) : kin a (b*a) 0 = -2*b*a^2 ∧ kin 0 a (b*a) = -2*b*a^2 ∧ kin (b*a) 0 a = -2*b*a^2 := by
 unfold kin
 constructor
 · grind
 · constructor <;> grind
theorem negativeR (x y z : F) : probe 2 x y z = 3*size x y z + 2*(x+y+z)^2 := by unfold probe size; grind
theorem positiveR (x y z : F) : probe (-2) x y z = size x y z + 2*((x-y)^2+(y-z)^2+(z-x)^2) := by unfold probe size; grind
theorem linear_recover (b x y z : F) : (x+b*y)-b*(y+b*z)+b^2*(z+b*x) = (1+b^3)*x := by grind
#print axioms physical
#print axioms positiveR
#print axioms linear_recover
end LQG.Canonical.MasterIntrinsicWardFrame

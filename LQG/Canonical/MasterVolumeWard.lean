import Std
namespace LQG.Canonical.MasterVolumeWard
open Lean.Grind Std
variable {R : Type} [Field R]
def kinetic (x y z : R) := x^2+y^2+z^2-(x+y+z)^2
theorem translateK (x y z u : R) : kinetic (x-u) (y-u) (z-u)=kinetic x y z+4*u*(x+y+z)-6*u^2 := by
 unfold kinetic; grind
def density128 (h d a : R) := (8*h+8*d*a-3*a^2)^2
theorem fourthDifference (h d a : R) :
 density128 h d (4*a)-4*density128 h d (3*a)+6*density128 h d (2*a)-4*density128 h d a+density128 h d 0=216*a^4 := by
 unfold density128; grind
theorem faceDerivative (x y z u : R) : ((2*x+u)*(2*y)*(2*z)-(2*x)*(2*y)*(2*z))=4*u*y*z := by grind
#print axioms translateK
#print axioms fourthDifference
end LQG.Canonical.MasterVolumeWard

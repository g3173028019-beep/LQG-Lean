import Std
namespace LQG.Geometry.PrivateTetraVolumeSkeleton
open Lean.Grind
variable {R:Type} [CommRing R]
/-- At a private through-edge the two old tangents are opposite. The
remaining two nonparallel tangents give two surviving terms of equal sign
AFTER Gauss closure; a smooth auxiliary circle would not do. -/
theorem corner (s q:R):s*q+(-s)*(-q)=2*s*q := by grind
/-- Two private subdivision points per original link, one new auxiliary
cycle through all of them; extra bivalent bends shift E and V equally. -/
theorem betti (e v bends:Int):
 (3*e+2*e+bends)-(v+2*e+bends)+1=(e-v+1)+2*e := by omega
theorem delete (e v:Int):(e-4)-(v-1)+1=(e-v+1)-3 := by omega
/-- Codimension of a common-axis or a nontrivial centre-fixed chord tuple. -/
theorem codim (b:Int) (h:2≤b): 2≤3*b-(b+2) := by omega
#print axioms corner
end LQG.Geometry.PrivateTetraVolumeSkeleton

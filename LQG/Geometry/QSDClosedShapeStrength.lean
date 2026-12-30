import LQG.Geometry.ClosedVectorReggePartners
namespace LQG.Geometry.QSDClosedShapeStrength
open LQG.Geometry.ClosedVectorReggePartners
def l2 (x y:V) (b:Bool):Rat:=3*W x y/(-q b)
def allWedges (b:Bool):Rat:=
 l2 f0 (f1 b) b+l2 f0 (f2 b) b+l2 f0 f3 b+l2 (f1 b) (f2 b) b+
 l2 (f1 b) f3 b+l2 (f2 b) f3 b
def mixratio (a b:Rat):Rat:=(a^2+b^2)/(2*a*b)
theorem full_action : (allWedges false,allWedges true)=(468/5,648/5) ∧
 allWedges true/allWedges false=18/13 := by decide +kernel
theorem measured_arcs : sq (f1 false) false/allWedges false=29/156 ∧
 sq (f1 true) true/allWedges true=89/216 := by decide +kernel
theorem two_actual_actions : mixratio (allWedges false) (allWedges true)=493/468 ∧
 mixratio (sq (f1 false) false) (sq (f1 true) true)=4381/2581 := by decide +kernel
#print axioms full_action
#print axioms two_actual_actions
end LQG.Geometry.QSDClosedShapeStrength

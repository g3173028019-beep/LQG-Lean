import LQG.Kinematics.AnalyticMeshFaceWordPivot
import LQG.Kinematics.PolymerFundamentalWilsonReference
/-! A private genuine subedge gives an exact independent center test
for *any* other contour omitting it, even if they share the rest of
their supports. No generic-frame or disjoint-loop assumption. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.CenterTest
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin Q V)
open LQG.Kinematics.PetalOrientation.WilsonReference.Fund
variable {R E F:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
theorem central (q:Spin R):minusOne*q=q*minusOne:=by
 apply Subtype.ext;change minusOne.val.prod q.val=q.val.prod minusOne.val
 apply Q.ext <;> dsimp [minusOne,Q.prod,V.dot,V.zero,V.plus,V.cross,V.scale] <;> grind
theorem inv_minus: (minusOne:Spin R)⁻¹=minusOne:=by
 apply Subtype.ext;change minusOne.val.bar=(minusOne:Spin R).val
 apply Q.ext <;> dsimp [minusOne,Q.bar,V.neg,V.zero] <;> grind
theorem through (b:Bool)(q:Spin R):signed b (minusOne*q)=minusOne*signed b q:=by
 cases b with
 | true=>rfl
 | false=>change (minusOne*q)⁻¹=minusOne*q⁻¹;rw [inv_mul,inv_minus,central]
def flip (p:E)(a:E→Spin R):E→Spin R:=put a p (minusOne*a p)
theorem face_change (c:Cut E F)(safe:c.clean)(a:E→Spin R):
 evalWord (flip c.pivot a) c.boundary=minusOne*evalWord a c.boundary:=by
 rw [←c.literal,←c.literal];unfold Cut.target flip
 rw [unaffected safe.1,unaffected safe.2,here,through,←assoc _ minusOne,←central,assoc,assoc]
 simp only [assoc]
theorem mixed_odd (c:Cut E F)(safe:c.clean)(other:SignedWord E)(miss:lacks c.pivot other)(a:E→Spin R):
 tr (evalWord (flip c.pivot a) c.boundary)*tr (evalWord (flip c.pivot a) other)=
 -(tr (evalWord a c.boundary)*tr (evalWord a other)):=by
 rw [face_change c safe,odd,flip,unaffected miss];grind
#print axioms mixed_odd
end LQG.Kinematics.AnalyticMesh.FaceElimination.CenterTest

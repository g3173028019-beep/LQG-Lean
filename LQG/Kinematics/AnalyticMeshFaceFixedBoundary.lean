import LQG.Kinematics.AnalyticMeshFaceEmbeddedBoundary
/-! Split-disk counterexample to conditioning on *all* exterior links.
The common chord is traversed in opposite directions. Holding the
outer boundary b fixed forces the second face to p⁻¹ b. The pointwise
four-quaternion identity determines its neighboring Wilson covariance
after Haar averaging, without assuming Gaussian components. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.BoundaryPair
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Graph Spin Q V)
variable {R:Type}[Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def faces (u x v:Spin R):Spin R×Spin R:=(u*x,x⁻¹*v)
theorem seam_cancels (u x v:Spin R):(faces u x v).1*(faces u x v).2=u*v:=by
 change (u*x)*(x⁻¹*v)=_;rw [assoc,inv_right]
theorem at_fixed_boundary (u x v:Spin R):(faces u x v).2=(faces u x v).1⁻¹*(u*v):=by
 rw [←seam_cancels u x v,inv_left]
theorem specified_iff (u v p q:Spin R):(∃x,faces u x v=(p,q)) ↔ p*q=u*v:=by
 constructor
 · rintro ⟨x,h⟩;have e:=seam_cancels u x v;rw [h] at e;exact e
 · intro e;refine ⟨u⁻¹*p,?_⟩
   apply Prod.ext
   · exact inv_right u p
   · have k:=at_fixed_boundary u (u⁻¹*p) v
     change _=(u*(u⁻¹*p))⁻¹*(u*v) at k;rw [inv_right,←e,inv_left] at k;exact k
theorem flat_same_trace (u x v:Spin R)(flat:u*v=1):
 (faces u x v).1.val.tr=(faces u x v).2.val.tr:=by
 rw [at_fixed_boundary,flat,unitR];rfl
inductive Axis | i | j | k
def raw (k:Axis):Q R:=match k with | .i=>⟨0,⟨1,0,0⟩⟩ | .j=>⟨0,⟨0,1,0⟩⟩ | .k=>⟨0,⟨0,0,1⟩⟩
def axis (k:Axis):Spin R:=⟨raw k,by cases k <;> dsimp [raw,Q.norm,V.dot] <;> grind⟩
def mixedQ (b q:Q R):R:=q.tr*(q.bar.prod b).tr
def mixed (b p:Spin R):R:=p.val.tr*(p⁻¹*b).val.tr
theorem quadrature (b p:Spin R):
 mixed b p+mixed b (axis .i*p)+mixed b (axis .j*p)+mixed b (axis .k*p)=2*b.val.tr:=by
 change mixedQ b.val p.val+mixedQ b.val ((raw .i).prod p.val)+mixedQ b.val ((raw .j).prod p.val)+mixedQ b.val ((raw .k).prod p.val)=_
 have n:=congrArg (fun k:R=>4*k*b.val.s) p.property
 dsimp [mixedQ,raw,Q.prod,Q.tr,Q.norm,Q.bar,V.dot,V.plus,V.neg,V.scale,V.cross] at n ⊢
 grind
#print axioms specified_iff
#print axioms quadrature
end LQG.Kinematics.AnalyticMesh.FaceElimination.BoundaryPair

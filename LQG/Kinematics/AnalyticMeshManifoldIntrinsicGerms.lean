import LQG.Kinematics.AnalyticMeshManifoldPulseGraph
/-! An end germ used by an actual manifold flux is attached to a closed
geometric edge support and its spatial end, not to any particular occurrence
or parameter orientation. Two repeated parametrizations give the same local
sign even though the signed function elsewhere on the edge can change. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es:List (Edge S R)}{F:Graph es}
theorem end_range {f:R→P}{m:List P}(a:Atom f m)(b:Bool):closedRange a.lo a.hi (endTime a b):=by
 have d:=a.direction;cases b <;> dsimp [endTime,closedRange] <;> constructor <;> grind
private theorem one_way (complete:orderComplete R)(c h:Cell F)(v w:Bool)
 (carrier:c.key=h.key)(ends:c.edge.path (endTime c.atom v)=h.edge.path (endTime h.atom w))
 (test:P→Prop)(onOther:endTest h.atom w (fun s=>test (h.edge.path s))):
 endTest c.atom v (fun s=>test (c.edge.path s)):=by
 let f:=c.edge.path;let g:=h.edge.path;let a:=c.atom;let b:=h.atom
 have same:sameCarrier a b:=converse_key a b carrier
 have cont:=actual_continuity complete f g same (topological_apart S c.edge.continuous h.edge.continuous)
    h.edge.embedded b.begin0 b.end1
 obtain ⟨r,rp,sign⟩:=onOther
 have mapped:=move_unique f g b.lo b.hi (endTime a v) (endTime b w) h.edge.embedded b.begin0 b.end1 (end_range b w) ends
 obtain ⟨δ,dp,localH⟩:=cont (endTime a v) (end_range a v) r rp
 refine ⟨δ,dp,?_⟩;intro s nb inside
 let z:=timeOf f g b.lo b.hi s
 obtain ⟨bound,equal⟩:=time_hit f g b.lo b.hi s (same.1 s (closed_of_open inside))
 have neL:z≠b.lo:=by intro e;have id:f s=g b.lo:=equal.trans (congrArg g e);exact a.free s inside (by change f s∈F.marks;rw [id];exact b.left)
 have neU:z≠b.hi:=by intro e;have id:f s=g b.hi:=equal.trans (congrArg g e);exact a.free s inside (by change f s∈F.marks;rw [id];exact b.right)
 have l:b.lo≤z:=bound.1;have u:z≤b.hi:=bound.2
 have small:=localH s (closed_of_open inside) nb;rw [mapped] at small
 change test (f s);rw [equal];exact sign z small ⟨by grind,by grind⟩
theorem physical_germ (complete:orderComplete R)(c h:Cell F)(v w:Bool)
 (carrier:c.key=h.key)(ends:c.edge.path (endTime c.atom v)=h.edge.path (endTime h.atom w))(φ:P→R):
 germSide c.atom v φ=germSide h.atom w φ:=by
 have eq (p:P→Prop):endTest c.atom v (fun s=>p (c.edge.path s)) ↔ endTest h.atom w (fun s=>p (h.edge.path s)):=
 ⟨one_way complete h c w v carrier.symm ends.symm p,one_way complete c h v w carrier ends p⟩
 unfold germSide;rw [eq (fun x=>0<φ x),eq (fun x=>φ x<0)]
variable {base:List (Edge S R)}{D:Graph base}{a:Cell D}{t:R}
theorem Disk.same_factor (complete:orderComplete R)(d:Disk a t)(K:P→Spin R)(c h:Cell F)(v w:Bool)
 (carrier:c.key=h.key)(ends:c.edge.path (endTime c.atom v)=h.edge.path (endTime h.atom w)):
 d.factor K c.atom v=d.factor K h.atom w:=by
 unfold factor;rw [ends,physical_germ complete c h v w carrier ends]
#print axioms physical_germ
#print axioms Disk.same_factor
end LQG.Kinematics.AnalyticMesh.AtlasGeom


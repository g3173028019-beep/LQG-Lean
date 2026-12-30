import LQG.Kinematics.AnalyticMeshManifoldIntrinsicGerms
/-! The actual Weyl step on an *entire* signed fine-graph configuration.
Every repeated or reversed edge occurrence consults the same physical
support/endpoint factor. This is stronger than producing separate
compatible-looking words for the chosen coarse edge and its spectators. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es base:List (Edge S R)}{D:Graph base}{a:Cell D}{t:R}
def endpointWitness (F:Graph es)(s:P→Prop)(x:P)(p:Cell F×Bool):Prop:=p.1.key=s ∧ p.1.edge.path (endTime p.1.atom p.2)=x
def Disk.port (d:Disk a t)(K:P→Spin R)(F:Graph es)(s:P→Prop)(x:P):Spin R:=
 if h:∃p,endpointWitness F s x p then let z:=Classical.choose h;d.factor K z.1.atom z.2 else 1
theorem Disk.actual_port (complete:orderComplete R)(d:Disk a t)(K:P→Spin R){F:Graph es}(c:Cell F)(v:Bool):
 d.port K F c.key (c.edge.path (endTime c.atom v))=d.factor K c.atom v:=by
 let x:=c.edge.path (endTime c.atom v)
 have existsW:∃p,endpointWitness F c.key x p:=⟨(c,v),rfl,rfl⟩
 change (if h:∃p,endpointWitness F c.key x p then let z:=Classical.choose h;d.factor K z.1.atom z.2 else 1)=_
 rw [dif_pos existsW];let z:=Classical.choose existsW
 have sp:endpointWitness F c.key x z:=Classical.choose_spec existsW
 exact d.same_factor complete K z.1 c z.2 v sp.1 sp.2
def Disk.acted (d:Disk a t)(K:P→Spin R)(F:Graph es)(W:Oriented P R):Oriented P R where
 read s x y:=d.port K F s x*W.read s x y*(d.port K F s y)⁻¹
 opposite s x y ne:=by rw [W.opposite _ _ _ ne];simp only [inv_mul,inv_inv,assoc]
theorem Disk.acted_atom (complete:orderComplete R)(d:Disk a t)(K:P→Spin R){F:Graph es}(W:Oriented P R)(c:Cell F):
 (d.acted K F W).onAtom c.atom=d.rot K W.onAtom c.atom:=by
 change d.port K F c.key (c.edge.path (endTime c.atom true))*W.onAtom c.atom*(d.port K F c.key (c.edge.path (endTime c.atom false)))⁻¹=_
 rw [d.actual_port complete K c true,d.actual_port complete K c false];rfl
theorem Disk.acted_tree (complete:orderComplete R)(d:Disk a t)(K:P→Spin R){F:Graph es}(W:Oriented P R)
 (e:Edge S R)(pres:e∈es){l h:R}(T:Tree e.path F.marks l h):
 (d.acted K F W).transport T=evalTree (d.rot K W.onAtom) T:=by
 apply eval_agrees;intro c _;exact d.acted_atom complete K W ⟨e,pres,c⟩
variable {F:Graph base}
theorem Disk.global_step (complete:orderComplete R)(ops:HoodOps S)(d:Disk a t)(G:PuncturedGraph a t)
 (inside:openRange a.atom.lo a.atom.hi t)(K:P→Spin R)(W:Oriented P R):
 let B:=d.acted K G.fine W
 B.transport (.join G.left G.right)=W.transport G.left*(K (a.edge.path t)*K (a.edge.path t))*W.transport G.right ∧
 ∀b∈basisOf D,b.key≠a.key→B.transport (b.tree G.contains)=W.transport (b.tree G.contains):=by
 constructor
 · rw [d.acted_tree complete K W _ a.present];exact d.actual_pulse ops K _ inside G.left G.right
 · intro b hb ne;rw [d.acted_tree complete K W _ b.present];exact d.spectator K b hb ne _ _
#print axioms Disk.acted_atom
#print axioms Disk.global_step
end LQG.Kinematics.AnalyticMesh.AtlasGeom


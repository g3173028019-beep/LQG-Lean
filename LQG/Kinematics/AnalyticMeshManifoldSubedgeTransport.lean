import LQG.Kinematics.AnalyticMeshManifoldCellSubedges
/-! Every common-graph assignment lifts to every finer chosen set of marks;
this is pointwise surjectivity, not just an equality of probability laws.
The geometric subarc seen as a standalone query has exactly the physical
coordinate of its original coarse cell, independent of all other markers. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def ones : (n:Nat)→Tuple (Spin R) n|0=>()|n+1=>(1,ones n)
theorem circuit_lifts {n m:Nat}(g:Gate n m)(x:Tuple (Spin R) m):∃z,run g z=x:=by
 induction g with
 | id=>exact ⟨x,rfl⟩
 | drop n=>cases x;exact ⟨ones n,rfl⟩
 | invert n=>obtain ⟨a,b⟩:=x;exact ⟨(a⁻¹,b),by simp only [run,inv_inv];rfl⟩
 | swap n=>obtain ⟨a,b,c⟩:=x;exact ⟨(b,a,c),rfl⟩
 | merge n=>obtain ⟨a,b⟩:=x;exact ⟨(a,1,b),by simp only [run,unitR];rfl⟩
 | under g ih=>obtain ⟨a,b⟩:=x;obtain ⟨z,eq⟩:=ih b;exact ⟨(a,z),by simp only [run,eq];rfl⟩
 | chain p q ih jh=>obtain ⟨u,ue⟩:=jh x;obtain ⟨v,ve⟩:=ih u;exact ⟨v,by simp [run,ve,ue]⟩
variable {S:Space P}{es ys:List (Edge S R)}{D:Graph es}
theorem lift_observations (complete:orderComplete R)(F:Graph es)(H:Graph ys)(incE:∀e∈es,e∈ys)(inc:∀p∈F.marks,p∈H.marks)
 (x:Tuple (Spin R) (width F)):
 ∃z:Tuple (Spin R) (width H),∀e (em:e∈es),query H z e (incE e em)=query F x e em:=by
 obtain ⟨c,ch⟩:=geometric_circuit complete F H incE inc
 obtain ⟨z,cz⟩:=circuit_lifts c x;refine ⟨z,?_⟩;intro e mem
 let A:=coordinates H z
 have r:vector H A=z:=vector_surjective H z
 have diag:=ch A;rw [r,cz] at diag
 rw [diag,read_vector,query_refines complete F H inc A e mem (incE _ mem)]
 rfl
theorem subedge_transport (F:Graph ys)(c:Cell D)(seen:c.subEdge∈ys)(W:Oriented P R)
 (U:Tree c.edge.path F.marks c.atom.lo c.atom.hi):
 W.transport (F.trees c.subEdge seen)=W.transport U:=by
 let k:=aff_chart c.edge.path c.atom.begin0 c.atom.direction c.atom.end1
 have both:=aff_end c.atom.lo c.atom.hi
 have w:=arbitrary_rising_word k (F.trees c.subEdge seen) U (by grind) (by grind) both.1 both.2
 rw [←word_on_tree W,←word_on_tree W,w];rfl
theorem subedge_projects (complete:orderComplete R)(H:Graph ys)(inc:∀p∈D.marks,p∈H.marks)
 (c:Cell D)(included:c.subEdge∈ys)(A:(P→Prop)→Spin R):
 query H (vector H A) c.subEdge included=signed c.orientation (projection D inc A c.key):=by
 rw [read_vector]
 let T:=c.tree inc;let W:=fromBank A
 have same:=subedge_transport H c included W T
 change W.transport (H.trees c.subEdge included)=_
 rw [same];exact (chosen_oriented_value complete inc A c T).symm
#print axioms circuit_lifts
#print axioms lift_observations
#print axioms subedge_projects
end LQG.Kinematics.AnalyticMesh.AtlasGeom


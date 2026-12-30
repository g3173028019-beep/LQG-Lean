import LQG.Kinematics.AnalyticMeshManifoldSubedgeTransport
/-! Actual finite-section disintegration: any coarse family, including
crossing/overlapping/duplicated arcs, is reconstructed solely from the
holonomies of its explicitly realised independent subarcs. The result
holds in *every* larger query chart, whether or not its marks contain
all the marks originally chosen. This is the bridge from a Kolmogorov
arc-index law to physical finite graph spin-network analysis. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es ys:List (Edge S R)}
def independentBank (D:Graph es)(obs:(c:Cell D)→c∈basisOf D→Spin R)(k:P→Prop):Spin R:=
 if hit:∃c:Cell D,c∈basisOf D ∧ c.key=k then
  let sp:=Classical.choose_spec hit;let c:=Classical.choose hit
  signed c.orientation (obs c sp.1) else 1
theorem sign_involutive (b:Bool)(x:Spin R):signed b (signed b x)=x:=by cases b <;> simp [signed,inv_inv]
theorem recover_key (D:Graph es)(A:(P→Prop)→Spin R)(obs:(c:Cell D)→c∈basisOf D→Spin R)
 (rule:∀c (h:c∈basisOf D),obs c h=signed c.orientation (A c.key))(k:P→Prop)(active:k∈(basisOf D).map Cell.key):
 independentBank D obs k=A k:=by
 obtain ⟨b,hb,eq⟩:=List.mem_map.mp active
 have existsB:∃c:Cell D,c∈basisOf D ∧ c.key=k:=⟨b,hb,eq⟩
 unfold independentBank;rw [dif_pos existsB]
 let c:=Classical.choose existsB;have sp:c∈basisOf D ∧ c.key=k:=Classical.choose_spec existsB
 change signed c.orientation (obs c sp.1)=A k;rw [rule,sign_involutive,sp.2]
theorem observations_recovered (complete:orderComplete R)(G:Graph es)(F:Graph ys)(compatible:coordinated ys)
 (old:∀e∈es,e∈ys)(added:∀c∈basisOf G,c.subEdge∈ys)(x:Tuple (Spin R) (width F)):
 let obs:=(fun c h=>query F x c.subEdge (added c h))
 ∀e (em:e∈es),query F x e (old e em)=observePath G (independentBank G obs) e em:=by
 let obs:=(fun c h=>query F x c.subEdge (added c h))
 obtain ⟨H,pins⟩:=joint_graph complete ys compatible (G.marks++F.marks)
 have inc:∀u∈G.marks,u∈H.marks:=fun u h=>pins u (List.mem_append.mpr (.inl h))
 have more:∀u∈F.marks,u∈H.marks:=fun u h=>pins u (List.mem_append.mpr (.inr h))
 obtain ⟨z,same⟩:=lift_observations complete F H (fun _ h=>h) more x
 let B:=coordinates H z;let A:=projection G inc B
 have qv:vector H B=z:=vector_surjective H z
 have rule (c:Cell G)(hc:c∈basisOf G):obs c hc=signed c.orientation (A c.key):=by
   have p:=subedge_projects complete H inc c (added c hc) B;rw [qv] at p
   exact (same c.subEdge (added c hc)).symm.trans p
 change ∀(e:Edge S R)(em:e∈es),query F x e (old e em)=observePath G (independentBank G obs) e em
 intro e em
 have coarse:=query_refines complete G H inc B e em (old e em)
 change query F x e _=_
 calc
  query F x e (old e em)=query H z e (old e em):=(same _ _).symm
  _=observePath G A e em:=coarse.symm
  _=observePath G (independentBank G obs) e em:=observe_only_on G e em A _ (fun k h=>(recover_key G A obs rule k h).symm)
#print axioms observations_recovered
end LQG.Kinematics.AnalyticMesh.AtlasGeom


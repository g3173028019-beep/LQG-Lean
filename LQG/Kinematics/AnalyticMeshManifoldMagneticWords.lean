import LQG.Kinematics.AnalyticMeshManifoldCoordinateRecovery
/-! Noncommuting signed words in a genuine independent subarc family.
Unlike an expression in abstract incidence keys, these indices are the
actual analytic subarcs of the original spatial path family. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es ys:List (Edge S R)}
attribute [local instance] Classical.propDecidable
namespace Magnetic
abbrev Slot (D:Graph es):={c:Cell D//c∈basisOf D}
abbrev used (D:Graph es)(k:P→Prop):Prop:=∃c:Cell D,c∈basisOf D ∧ c.key=k
def ofKey (D:Graph es)(k:P→Prop)(h:used D k):Slot D:=⟨Classical.choose h,(Classical.choose_spec h).1⟩
def oriented (sign arrow:Bool):Bool:=if arrow then sign else !sign
theorem signed_signed (s r:Bool)(x:Spin R):signed (oriented s r) x=signed s (signed r x):=by
 cases s <;> cases r <;> simp [oriented,signed,inv_inv]
abbrev allowed (D:Graph es)(w:SignedWord (P→Prop)):=∀p∈w,used D p.1
def reindex (D:Graph es):(w:SignedWord (P→Prop))→allowed D w→SignedWord (Slot D)
 | [],_=>[]
 | p::ps,ok=>
   let a:=ofKey D p.1 (ok p List.mem_cons_self)
   (a,oriented p.2 a.val.orientation)::reindex D ps (fun k h=>ok k (List.mem_cons_of_mem _ h))
theorem reindex_transport (D:Graph es)(f:Slot D→Spin R)(w:SignedWord (P→Prop))(ok:allowed D w):
 evalWord f (reindex D w ok)=evalWord (independentBank D (fun c h=>f ⟨c,h⟩)) w:=by
 induction w with
 | nil=>rfl
 | cons p ps ih=>
   let h:=ok p List.mem_cons_self;let a:=ofKey D p.1 h;let tail:allowed D ps:=fun k hk=>ok k (List.mem_cons_of_mem _ hk)
   change signed (oriented p.2 a.val.orientation) (f a)*evalWord _ (reindex D ps tail)=
      signed p.2 (independentBank D (fun c hc=>f ⟨c,hc⟩) p.1)*evalWord _ ps
   rw [ih tail,signed_signed];unfold independentBank;rw [dite_eq_left h];rfl
theorem query_used (D:Graph es)(p:QueryArc es):allowed D (queryWord D p):=by
 intro k hk;have member:k.1∈keys (queryWord D p):=List.mem_map.mpr ⟨k,hk,rfl⟩
 rw [queryKeys] at member;obtain ⟨a,mem,eq⟩:=List.mem_map.mp member
 obtain ⟨b,hb,bk⟩:=List.mem_map.mp (represents D ⟨p.val,p.property,a⟩)
 exact ⟨b,hb,bk.trans eq⟩
def subarcWord (D:Graph es)(p:QueryArc es):SignedWord (Slot D):=reindex D _ (query_used D p)
theorem subarc_read (D:Graph es)(p:QueryArc es)(x:Slot D→Spin R):
 evalWord x (subarcWord D p)=observePath D (independentBank D (fun c h=>x ⟨c,h⟩)) p.val p.property:=by
 rw [subarcWord,reindex_transport]
 exact (actual_evaluation _ _).trans (word_on_tree _ _)
theorem holds_at_refinement (complete:orderComplete R)(D:Graph es)(F:Graph ys)(coord:coordinated ys)
 (old:∀e∈es,e∈ys)(added:∀c∈basisOf D,c.subEdge∈ys)(p:QueryArc es)(x:Tuple (Spin R) (width F)):
 evalWord (fun i:Slot D=>query F x i.val.subEdge (added _ i.property)) (subarcWord D p)=
 query F x p.val (old _ p.property):=by
 rw [subarc_read]
 exact (observations_recovered complete D F coord old added x p.val p.property).symm
#print axioms subarc_read
#print axioms holds_at_refinement
end Magnetic
end LQG.Kinematics.AnalyticMesh.AtlasGeom

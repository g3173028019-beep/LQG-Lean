import LQG.Kinematics.AnalyticMeshManifoldIndependentBlocks
import LQG.Kinematics.AnalyticMeshCylinderExpressions
/-! Pull a coarse physical-path query to any finer common graph, with any
set of added edges. Its value agrees on *every* finer holonomy assignment,
not just in expectation or almost everywhere. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es ys:List (Edge S R)}
def observePath (D:Graph es)(A:(P→Prop)→Spin R)(e:Edge S R)(he:e∈es):Spin R:=(fromBank A).transport (D.trees e he)
theorem observe_only_on (D:Graph es)(e:Edge S R)(h:e∈es)(A B:(P→Prop)→Spin R)
 (agree:∀k∈(basisOf D).map Cell.key,A k=B k):observePath D A e h=observePath D B e h:=by
 have congruence {l u:R}(T:Tree e.path D.marks l u):(fromBank A).transport T=(fromBank B).transport T:=by
   induction T with
   | leaf a=>
     have eq:=agree (imageKey a) (represents D ⟨e,h,a⟩)
     rw [Oriented.leaf,Oriented.leaf];change signed _ (A (imageKey a))=signed _ (B (imageKey a));rw [eq]
   | join L H i j=>rw [Oriented.join,Oriented.join,i,j]
 exact congruence _
theorem query_refines (complete:orderComplete R)(D:Graph es)(F:Graph ys)(inc:∀x∈D.marks,x∈F.marks)
 (A:(P→Prop)→Spin R)(e:Edge S R)(he:e∈es)(hf:e∈ys):
 observePath D (projection D inc A) e he=observePath F A e hf:=by
 have build {l u:R}(T:Tree e.path D.marks l u):
    ∃U:Tree e.path F.marks l u,(fromBank (projection D inc A)).transport T=(fromBank A).transport U:=by
   induction T with
   | leaf a=>
     let c:Cell D:=⟨e,he,a⟩;let V:=c.tree inc
     exact ⟨V,((fromBank _).leaf _).trans (chosen_oriented_value complete inc A c V)⟩
   | join L H il ih=>
     obtain ⟨A,al⟩:=il;obtain ⟨B,be⟩:=ih
     exact ⟨.join A B,by rw [Oriented.join,Oriented.join,al,be]⟩
 obtain ⟨U,eq⟩:=build (D.trees e he);exact eq.trans ((fromBank A).tree_independent U (F.trees e hf))
def width (D:Graph es):Nat:=(basisOf D).length
def vector (D:Graph es)(A:(P→Prop)→Spin R):Tuple (Spin R) (width D):=pack (fun e=>A e.key) (basisOf D)
def coordinates (D:Graph es)(x:Tuple (Spin R) (width D)):(P→Prop)→Spin R:=fill Cell.key 1 (basisOf D) x
def query (D:Graph es)(x:Tuple (Spin R) (width D))(e:Edge S R)(he:e∈es):Spin R:=observePath D (coordinates D x) e he
theorem vector_surjective (D:Graph es)(x:Tuple (Spin R) (width D)):vector D (coordinates D x)=x:=fill_realizes _ _ (distinguished D) _ x
theorem read_vector (D:Graph es)(A:(P→Prop)→Spin R)(e:Edge S R)(he:e∈es):query D (vector D A) e he=observePath D A e he:=
 observe_only_on D e he _ _ (fun k h=>fill_pack (default:=1) Cell.key (basisOf D) A k h)
def expression (D:Graph es)(e:Edge S R)(he:e∈es):Expr (width D):=wordExpr Cell.key (basisOf D) ((word (D.trees e he)).map Symbol.signedKey)
theorem eval_query (D:Graph es)(x:Tuple (Spin R) (width D))(e:Edge S R)(he:e∈es):
 value (expression D e he) x=query D x e he:=
 (word_corr Cell.key (basisOf D) _ x).trans ((actual_evaluation (coordinates D x) _).trans (word_on_tree _ _))
#print axioms query_refines
#print axioms eval_query
end LQG.Kinematics.AnalyticMesh.AtlasGeom

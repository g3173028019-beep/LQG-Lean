import LQG.Kinematics.AnalyticMeshManifoldLocalCharts
import LQG.Kinematics.AnalyticMeshOrientedCarrier
/-! One finite common geometric graph for regular local curves traversing
any number of spatial charts, in a Hausdorff ambient space. A shared
coordinate chart is needed only at a point of actual pairwise contact.
No global embedding of the manifold into R³ or global edge time. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Edge (S:Space P)(R:Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] where
 path:R→P
 continuous:ContinuousInto S path
 embedded:embedding path
def coordinated {S:Space P}(es:List (Edge S R)):Prop:=∀f∈es,∀g∈es,∀t u,segment t→segment u→f.path t=g.path u→
 ∃C:LocalMap S (f.path t) (V R),localClause (C.coord∘f.path) (C.coord∘g.path) (t,u)
structure Graph {S:Space P}(es:List (Edge S R)) where
 marks:List P
 trees:(e:Edge S R)→e∈es→Tree e.path marks 0 1
 geometric:∀e∈es,∀g∈es,∀a:Atom e.path marks,∀b:Atom g.path marks,sameCarrier a b ∨ jointEnds a b
theorem joint_graph (complete:orderComplete R){S:Space P}(es:List (Edge S R))(compat:coordinated es)(wanted:List P):
 ∃G:Graph es,∀x∈wanted,x∈G.marks:=by
 classical
 let U:Type:={e:Edge S R//e∈es}
 have iso (f g:U):∃L:List P,∀t s,segment t→segment s→f.val.path t=g.val.path s→
   f.val.path t∈L ∨ commonGerm f.val.path g.val.path (t,s):=
     exceptional_positions complete _ _ (manifold_alternative S (V R) f.val.continuous g.val.continuous (compat _ f.property _ g.property))
 let pick:=fun f g=>Classical.choose (iso f g)
 let X:=es.attach.flatMap (fun f=>es.attach.flatMap (fun g=>pick f g))
 let ends:=es.flatMap (fun f=>[f.path 0,f.path 1])
 let m:=wanted++ends++X
 have endM (e:Edge S R)(h:e∈es)(p:P)(k:p∈[e.path 0,e.path 1]):p∈m:=
   List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,h,k⟩))))
 have marked (f g:U)(p:P)(h:p∈pick f g):p∈m:=List.mem_append.mpr (.inr (List.mem_flatMap.mpr
   ⟨f,List.mem_attach ..,List.mem_flatMap.mpr ⟨g,List.mem_attach ..,h⟩⟩))
 have mesh (e:Edge S R)(h:e∈es):Nonempty (Tree e.path m 0 1):=physical_tree e.path m e.embedded (endM e h _ (by simp)) (endM e h _ (by simp))
 refine ⟨⟨m,fun e h=>Classical.choice (mesh e h),?_⟩,fun x h=>List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))⟩
 intro e he g hg a b
 apply nonoverlap complete a b (topological_apart S e.continuous g.continuous)
 intro t s ht hs eq fresh
 let F:U:=⟨e,he⟩;let H:U:=⟨g,hg⟩
 rcases Classical.choose_spec (iso F H) t s ht hs eq with seen|matchGerm
 · exact False.elim (fresh (marked F H _ seen))
 · exact matchGerm
#print axioms joint_graph
end LQG.Kinematics.AnalyticMesh.AtlasGeom

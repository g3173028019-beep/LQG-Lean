import LQG.Kinematics.AnalyticMeshManifoldIndependentArcs
/-! A named family of independent geometric arcs, for finite graph
matrix integration. Sources of the Haar circuit are the actual ambient
graph, not an external product model. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P I:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}
theorem named_arc_product (D:Graph es)(ps:List I)(arc:I→QueryArc es)
 (apart:ps.Pairwise (fun i j=>noShared (arc i) (arc j))):
 ∃g:Gate (width D) ps.length,∀z:Tuple (Spin R) (width D),run g z=pack (fun i:I=>query D z (arc i).val (arc i).property) ps:=by
 let w:=fun i=>queryWord D (arc i)
 have legal:legalWords (ps.map w):=by
   have q:=legal_queries D (ps.map arc) ((List.pairwise_map).mpr apart)
   simpa only [List.map_map,Function.comp_def,w] using q
 have uses:∀k∈allKeys (ps.map w),k∈(basisOf D).map Cell.key:=by
   intro k hk;obtain ⟨q,mem,h⟩:=List.mem_flatMap.mp hk;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
   change k∈keys (queryWord D (arc i)) at h;rw [queryKeys] at h;obtain ⟨e,_,rfl⟩:=List.mem_map.mp h
   exact represents D ⟨(arc i).val,(arc i).property,e⟩
 obtain ⟨g,law⟩:=labelled_compile (R:=R) (basisOf D) Cell.key ps w legal uses
 refine ⟨g,?_⟩;intro z;let W:=coordinates D z;have l:=law W
 change run g (vector D W)=_ at l;rw [vector_surjective] at l
 exact l.trans (pack_on ps _ _ (fun i _=>(actual_evaluation W _).trans (word_on_tree _ _)))
#print axioms named_arc_product
end LQG.Kinematics.AnalyticMesh.AtlasGeom

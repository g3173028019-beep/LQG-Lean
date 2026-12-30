import LQG.Kinematics.AnalyticMeshManifoldPathCylinder
/-! Finite Kolmogorov certificate on intrinsic overlapping paths in a
three-manifold. Construct one actual finer geometric presentation in
the ambient manifold and two explicitly Haar-preserving circuits that
agree pointwise on every jointly queried oriented path, independent of
how either finite chart and its edge orientation choices were picked. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es ys:List (Edge S R)}
theorem geometric_circuit (complete:orderComplete R)(D:Graph es)(F:Graph ys)(sub:∀p∈es,p∈ys)(inc:∀x∈D.marks,x∈F.marks):
 ∃c:Gate (width F) (width D),∀A:(P→Prop)→Spin R,run c (vector F A)=vector D (projection D inc A):=by
 have present:∀k∈allKeys ((basisOf D).map (coordinateWord inc)),k∈(basisOf F).map Cell.key:=by
   intro k h;obtain ⟨w,mem,wk⟩:=List.mem_flatMap.mp h
   obtain ⟨o,_,rfl⟩:=List.mem_map.mp mem
   obtain ⟨a,_,eq⟩:=(physical_word_support inc o k).1 wk
   exact eq ▸ represents F ⟨o.edge,sub _ o.present,a⟩
 obtain ⟨c,h⟩:=labelled_compile (R:=R) (basisOf F) Cell.key (basisOf D) (coordinateWord inc) (physical_legal D inc) present
 refine ⟨c,?_⟩;intro A;exact (h A).trans (pack_on (basisOf D) _ _ (fun o _=>(projection_key complete inc A o).symm))
theorem manifold_Kolmogorov (complete:orderComplete R)(D:Graph es)(E:Graph ys)(sub:∀p∈es,p∈ys)(work:coordinated ys):
 ∃n:Nat,∃l:Gate n (width D),∃r:Gate n (width E),∀x:Tuple (Spin R) n,∀p (hp:p∈es),
 query D (run l x) p hp=query E (run r x) p (sub _ hp):=by
 obtain ⟨F,inc⟩:=joint_graph complete ys work (D.marks++E.marks)
 have L:∀z∈D.marks,z∈F.marks:=fun z h=>inc z (List.mem_append.mpr (.inl h))
 have U:∀z∈E.marks,z∈F.marks:=fun z h=>inc z (List.mem_append.mpr (.inr h))
 obtain ⟨l,lh⟩:=geometric_circuit complete D F sub L
 obtain ⟨r,rh⟩:=geometric_circuit complete E F (fun _ h=>h) U
 refine ⟨width F,l,r,?_⟩;intro x p hp
 let A:=coordinates F x
 have recover:vector F A=x:=vector_surjective F x
 have left:=lh A;have right:=rh A;rw [recover] at left right
 rw [left,right,read_vector,read_vector]
 exact (query_refines complete D F L A p hp (sub _ hp)).trans (query_refines complete E F U A p (sub _ hp) (sub _ hp)).symm
#print axioms geometric_circuit
#print axioms manifold_Kolmogorov
end LQG.Kinematics.AnalyticMesh.AtlasGeom

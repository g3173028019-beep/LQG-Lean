import LQG.Kinematics.AnalyticMeshActualSubdivision
/-! One *simultaneous* finite embedded graph refines an arbitrary finite
family of continuous injective spatial paths with analytic contact germs.
User-specified spatial vertices can be included without iteration. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R I:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem finite_family (complete:orderComplete R)(F:I→R→V R)(edges:List I)(wanted:List (V R))
 (continuous:∀i∈edges,pathContinuous (F i))(embedded:∀i∈edges,embedding (F i))
 (contacts:∀i∈edges,∀j∈edges,localAlternative (F i) (F j)):
 ∃m:List (V R),(∀x∈wanted,x∈m) ∧
 (∀i∈edges,Nonempty (Tree (F i) m 0 1)) ∧
 (∀i∈edges,∀j∈edges,∀a:Atom (F i) m,∀b:Atom (F j) m,sameCarrier a b ∨ jointEnds a b):=by
 classical
 let pair:=fun i j:I=>if hi:i∈edges then if hj:j∈edges then
     Classical.choose (exceptional_positions complete (F i) (F j) (contacts i hi j hj)) else [] else []
 have good (i j:I)(hi:i∈edges)(hj:j∈edges):
    ∀t s,segment t→segment s→F i t=F j s→F i t∈pair i j ∨ commonGerm (F i) (F j) (t,s):=by
   dsimp [pair];rw [dif_pos hi,dif_pos hj];exact Classical.choose_spec (exceptional_positions complete (F i) (F j) (contacts i hi j hj))
 let ends:=edges.flatMap (fun i=>[F i 0,F i 1])
 let more:=edges.flatMap (fun i=>edges.flatMap (fun j=>pair i j))
 let marks:=wanted++ends++more
 have endMark (i:I)(hi:i∈edges):F i 0∈marks ∧ F i 1∈marks:=by
   have one (x:V R)(k:x∈[F i 0,F i 1]):x∈marks:=List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨i,hi,k⟩))))
   exact ⟨one _ (by simp),one _ (by simp)⟩
 refine ⟨marks,fun x h=>List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h))),?_,?_⟩
 · intro i hi;exact physical_tree (F i) marks (embedded _ hi) (endMark _ hi).1 (endMark _ hi).2
 · intro i hi j hj a b;apply nonoverlap complete a b (vector_apart _ _ (continuous _ hi) (continuous _ hj))
   intro t s ht hs eq unmarked;rcases good i j hi hj t s ht hs eq with marked|ok
   · exact False.elim (unmarked (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,marked⟩⟩))))
   · exact ok
#print axioms finite_family
end LQG.Kinematics.AnalyticMesh

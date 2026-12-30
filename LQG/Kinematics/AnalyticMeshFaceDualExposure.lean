import LQG.Kinematics.AnalyticMeshFaceShelling
import LQG.Kinematics.WilsonGraphFrame
/-! The correct face-independence assumption is dual incidence with a
reachable *free exterior*, not disjoint faces. Every nonempty remaining
face set has a boundary pivot not used by any other member. Query lists
may omit faces, and nonpivot boundary links can be retained as spectators. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
open LQG.Kinematics.PetalOrientation (Graph)
variable {E F:Type}
attribute [local instance] Classical.propDecidable
structure Sheet (E F:Type) where
 dual:Graph (Option F) E
 word:F→SignedWord E
 occurrence:∀f e,e∈(word f).map Prod.fst ↔ dual.s e=some f ∨ dual.t e=some f
 simple:∀f,((word f).map Prod.fst).Nodup
 toFace:∀f,Nonempty (dual.Walk none (some f))
def cutIn (U:F→Prop):Option F→Prop | none=>False | some f=>U f
theorem reach_cross (G:Graph (Option F) E)(U:F→Prop){a b:Option F}(p:G.Walk a b)
 (nx:¬cutIn U a)(inside:cutIn U b):
 ∃e:E,(cutIn U (G.s e) ∧ ¬cutIn U (G.t e))∨(cutIn U (G.t e) ∧ ¬cutIn U (G.s e)):=by
 induction p with
 | nil=>exact False.elim (nx inside)
 | forward e p ih=>by_cases early:cutIn U (G.s e);exact ih early;exact ⟨e,.inr ⟨inside,early⟩⟩
 | backward e p ih=>by_cases early:cutIn U (G.t e);exact ih early;exact ⟨e,.inl ⟨inside,early⟩⟩
private theorem only_endpoint (U:F→Prop)(e f:Option F)(yes:cutIn U e)(no:¬cutIn U f):
 ∃a:F,U a ∧ e=some a ∧ ∀b:F,U b→(e=some b ∨ f=some b)→b=a:=by
 cases e with
 | none=>exact False.elim yes
 | some a=>
   refine ⟨a,yes,rfl,?_⟩;intro b bU edge
   rcases edge with both|other
   · exact (Option.some.inj both).symm
   · exact False.elim (no (other ▸ bU))
theorem Sheet.expose (G:Sheet E F)(U:F→Prop)(existsF:∃f,U f):
 ∃f:F,∃e:E,U f ∧ e∈(G.word f).map Prod.fst ∧ ∀q:F,U q→e∈(G.word q).map Prod.fst→q=f:=by
 obtain ⟨a,ha⟩:=existsF;obtain ⟨p⟩:=G.toFace a
 obtain ⟨e,either⟩:=reach_cross G.dual U p (fun x=>x) ha
 rcases either with ⟨yes,no⟩|⟨yes,no⟩
 · obtain ⟨f,good,identity,unique⟩:=only_endpoint U _ _ yes no
   exact ⟨f,e,good,(G.occurrence f e).2 (.inl identity),fun q h v=>unique q h ((G.occurrence q e).1 v)⟩
 · obtain ⟨f,good,identity,unique⟩:=only_endpoint U _ _ yes no
   exact ⟨f,e,good,(G.occurrence f e).2 (.inr identity),fun q h v=>unique q h (((G.occurrence q e).1 v).symm)⟩
theorem split_face (w:SignedWord E)(f:F)(e:E)(good:(w.map Prod.fst).Nodup)(used:e∈w.map Prod.fst):
 ∃p:Cut E F,p.face=f ∧ p.pivot=e ∧ p.boundary=w ∧ p.clean:=by
 obtain ⟨⟨k,forward⟩,picked,eq⟩:=List.mem_map.mp used;dsimp at eq;subst k
 obtain ⟨as,bs,word⟩:=List.mem_iff_append.mp picked
 refine ⟨⟨f,e,forward,as,bs⟩,rfl,rfl,word.symm,?_⟩
 rw [word,List.map_append,List.map_cons] at good
 have all:=List.pairwise_append.mp good
 exact ⟨fun mem=>all.2.2 e mem e List.mem_cons_self rfl,(List.nodup_cons.mp all.2.1).1⟩
#print axioms Sheet.expose
#print axioms split_face
end LQG.Kinematics.AnalyticMesh.FaceElimination

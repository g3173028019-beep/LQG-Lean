import LQG.Kinematics.RationalCarrierContacts
import LQG.Kinematics.PolymerTetrahedralCofactors
/-! Common scalar coordinate for an arbitrary finite collection of
nonzero spatial tangents at an embedded-arc contact. No globally
monotone coordinate/implicit defining equation for either curve is
required. The moment curve (1,z,z²) avoids all bad tangent planes. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
universe u
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def project (z:R)(v:V R):R:=v.x+z*v.y+z*z*v.z
def regular (v:V R):Prop:=v.x≠0 ∨ v.y≠0 ∨ v.z≠0
theorem true_linear (a z:R)(u v:V R):
 project z (add u (scale a v))=project z u+a*project z v:=by dsimp [project,add,scale];grind
theorem polynomial (v:V R)(z:R):RationalContacts.val [v.x,v.y,v.z] z=project z v:=by
 dsimp [RationalContacts.val,project];grind
theorem not_zero (v:V R)(h:regular v):∃z:R,project z v≠0:=by
 by_cases a:project 0 v=0
 · by_cases b:project 1 v=0
   · by_cases c:project (-1) v=0
     · dsimp [regular,project] at *;grind
     · exact ⟨-1,c⟩
   · exact ⟨1,b⟩
 · exact ⟨0,a⟩
theorem forbidden (v:V R)(h:regular v):
 ∃l:List R,l.length≤3 ∧ ∀z:R,project z v=0→z∈l:=by
 obtain ⟨t,n⟩:=not_zero v h
 obtain ⟨l,b,all⟩:=RationalContacts.finite_roots [v.x,v.y,v.z] ⟨t,by rwa [polynomial]⟩
 exact ⟨l,b,fun t eq=>all _ (by rwa [polynomial])⟩
theorem union_bad (vs:List (V R))(ok:∀v∈vs,regular v):
 ∃bad:List R,∀v∈vs,∀z,project z v=0→z∈bad:=by
 induction vs with
 | nil=>exact ⟨[],by simp⟩
 | cons v vs ih=>
  obtain ⟨s,_,cover⟩:=forbidden v (ok _ (by simp))
  obtain ⟨t,rest⟩:=ih (fun v a=>ok v (by simp [a]))
  refine ⟨s++t,?_⟩;intro w mem z h
  rcases List.mem_cons.mp mem with rfl|q
  · exact List.mem_append.mpr (Or.inl (cover _ h))
  · exact List.mem_append.mpr (Or.inr (rest _ q _ h))
theorem above (l:List R):∃z:R,∀x∈l,x<z:=by
 induction l with
 | nil=>exact ⟨1,by simp⟩
 | cons x l ih=>obtain ⟨b,h⟩:=ih
                by_cases c:x≤b
                · refine ⟨b+1,?_⟩;intro y p;rcases List.mem_cons.mp p with rfl|q <;> first | grind | (have k:=h _ q;grind)
                · refine ⟨x+1,?_⟩;intro y p;rcases List.mem_cons.mp p with rfl|q <;> first | grind | (have k:=h _ q;grind)
theorem common_coord (tangents:List (V R))(ok:∀v∈tangents,regular v):
 ∃z:R,∀v∈tangents,project z v≠0:=by
 obtain ⟨bad,cover⟩:=union_bad tangents ok
 obtain ⟨z,out⟩:=above bad;exact ⟨z,fun v h zero=>by have impossible:=out z (cover v h z zero);grind⟩
#print axioms common_coord
end LQG.Kinematics.AnalyticMesh

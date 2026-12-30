import LQG.Kinematics.TorusKnotRationalAtlas
import LQG.Kinematics.PhysicalSharedVertexDescent
/-! A true finite joint contact list and a finite full spatial Gauss test
for any number of distinct compact rational supports. The test observes
the full monodromy of each support and transports from one basepoint to
its actual intersection sites. No condition at any private phase needs
checking, even if one support meets another at tangential or triple points.
Coincident support labels must first be identified, not silently counted
as independent circles. -/
namespace LQG.Kinematics.Trefoil.ContactGraph
open Lean.Grind ClosedCarrier ClosedCarrier.Gluing
universe u v w
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {C:Type v}
def Same (A B:CompactModel R):Prop:=∀p,A.cut p=0 ↔ B.cut p=0
theorem true_pair (A B:CompactModel R) (ne:¬Same A B):
    ∃sites:List (Space R),∀p,p∈sites ↔ A.cut p=0 ∧ B.cut p=0:=by
  classical
  obtain e|⟨xs,all⟩:=finite_spatial_graph A B
  · exact False.elim (ne e)
  · refine ⟨xs.filter (fun p=>decide (A.cut p=0 ∧ B.cut p=0)),fun p=>?_⟩
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun ⟨a,b⟩=>⟨all p a b,a,b⟩⟩
variable (M:C→CompactModel R)
def Separated:Prop:=∀i j,i≠j→¬Same (M i) (M j)
noncomputable def pair (sep:Separated M) (i j:C):List (Space R):=by
  classical
  exact if eq:i=j then [] else Classical.choose (true_pair (M i) (M j) (sep i j eq))
theorem pair_eq (sep:Separated M) (i j:C) (x:Space R):
    x∈pair M sep i j ↔ i≠j ∧ (M i).cut x=0 ∧ (M j).cut x=0:=by
  classical
  by_cases e:i=j
  · simp [pair,e]
  · unfold pair;rw [dif_neg e,Classical.choose_spec (true_pair (M i) (M j) (sep i j e)) x]
    exact ⟨fun h=>⟨e,h⟩,fun h=>h.2⟩
noncomputable def allCuts (sep:Separated M) (cs:List C):List (Space R):=
  cs.flatMap fun i=>cs.flatMap fun j=>pair M sep i j
theorem full_union (sep:Separated M) (cs:List C) (p:Space R):p∈allCuts M sep cs ↔
    ∃i∈cs,∃j∈cs,i≠j ∧ (M i).cut p=0 ∧ (M j).cut p=0:=by
  simp only [allCuts,List.mem_flatMap,pair_eq]
/-- A finite joint refinement works for *both* requested lists at once.
Redundant entries in the witness list do not duplicate any group variables. -/
theorem common_refinement (sep:Separated M) (xs ys:List C):
    ∃ks:List (Space R),∀p,p∈ks ↔ ∃i,(i∈xs ∨ i∈ys) ∧
      ∃j,(j∈xs ∨ j∈ys) ∧ i≠j ∧ (M i).cut p=0 ∧ (M j).cut p=0:=by
  refine ⟨allCuts M sep (xs++ys),fun p=>?_⟩
  simp only [full_union,List.mem_append]
def bank:Atlas C (Space R):=⟨fun i=>{p:Space R // (M i).cut p=0},fun _ p=>p.val⟩
variable {G:Type w} [One G] [Mul G] [Inv G] [Laws G]
/-- One finite set of equations involving transports to actual contacts.
For each shared point there is only one phase for each incident support. -/
def agrees (xs:List (Space R)) (A B:Coordinates (bank M) G) (k:C→G):Prop:=
  ∀p∈xs,∀(i j:C) (h:(M i).cut p=0) (h':(M j).cut p=0),
    atGauge (bank M) A B k i ⟨p,h⟩=atGauge (bank M) A B k j ⟨p,h'⟩
theorem contact_matching (sep:Separated M) (cs:List C) (covers:∀i,i∈cs)
    (A B:Coordinates (bank M) G) (k:C→G):
    Matching (bank M) A B k ↔ agrees M (allCuts M sep cs) A B k:=by
  constructor
  · intro all p _ i j h h';exact all i ⟨p,h⟩ j ⟨p,h'⟩ rfl
  · intro observed i x j y eq
    obtain ⟨p,hp⟩:=x;obtain ⟨q,hq⟩:=y
    change p=q at eq;subst q
    by_cases id:i=j
    · subst j;rfl
    · have hit: p∈allCuts M sep cs:=(full_union M sep cs p).mpr ⟨i,covers i,j,covers j,id,hp,hq⟩
      exact observed p hit i j hp hq
theorem finite_spatial_test (sep:Separated M) (cs:List C) (covers:∀i,i∈cs) (b:∀i,(bank M).Phase i)
    (A B:Fields (G:=G) (bank M)):
    Spatial (bank M) A B ↔ ∃k:C→G,(∀i,(B i).monodromy (b i)=k i*(A i).monodromy (b i)*(k i)⁻¹) ∧
      agrees M (allCuts M sep cs) (Gluing.recover (bank M) b A) (Gluing.recover (bank M) b B) k:=by
  rw [fields_iff_matching (bank M) b];constructor
  · rintro ⟨k,cycles,matchAt⟩;exact ⟨k,cycles,(contact_matching M sep cs covers _ _ k).mp matchAt⟩
  · rintro ⟨k,cycles,observed⟩;exact ⟨k,cycles,(contact_matching M sep cs covers _ _ k).mpr observed⟩
#print axioms full_union
#print axioms common_refinement
#print axioms finite_spatial_test
end LQG.Kinematics.Trefoil.ContactGraph

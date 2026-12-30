/- Safe radial arc histories: abstract deletion of genuine latest
fundamental arcs, where 'after a b' means b is closer on one shared germ.
The graph-domain and spin-label interpretation is proved in the note.
Stable residues uniquely survive any terminal deletion order. -/
namespace LQG.Geometry.QSDArcParentPeeling
abbrev Blocker := Nat→Nat→Bool
abbrev Eligible := Nat→Bool
def subset (xs ys:List Nat) := ∀ a, a∈xs→a∈ys
def remove (xs:List Nat) (a:Nat) := xs.filter (fun x=>x != a)
def stable (eligible:Eligible) (after:Blocker) (xs:List Nat) :=
 ∀ a, a∈xs→eligible a=true→∃ b, b∈xs ∧ after a b=true
def removable (eligible:Eligible) (after:Blocker) (xs:List Nat) (a:Nat) :=
 a∈xs ∧ eligible a=true ∧ ∀ b, b∈xs→after a b=false
theorem deletion_subset (xs:List Nat) (a:Nat) :
 subset (remove xs a) xs := by
 intro x hx
 exact (List.mem_filter.mp hx).1
theorem stable_survives_step (eligible:Eligible) (after:Blocker)
 (S xs:List Nat) (a:Nat)
 (hs:stable eligible after S) (hS:subset S xs)
 (hrem:removable eligible after xs a) :
 subset S (remove xs a) := by
 intro x hx
 have hnot : x≠a := by
   intro hh
   subst x
   obtain ⟨b,hb,hafter⟩:=hs a hx hrem.2.1
   have hfalse:=hrem.2.2 b (hS b hb)
   simp [hafter] at hfalse
 exact List.mem_filter.mpr ⟨hS x hx,by simp [hnot]⟩

inductive Peels (eligible:Eligible) (after:Blocker) : List Nat→List Nat→Prop
 | refl (xs:List Nat) : Peels eligible after xs xs
 | next {xs ys:List Nat} (a:Nat) :
   removable eligible after xs a →
   Peels eligible after (remove xs a) ys →
   Peels eligible after xs ys

theorem stable_survives_all (eligible:Eligible) (after:Blocker)
 (S xs ys:List Nat) (h:Peels eligible after xs ys)
 (hs:stable eligible after S) (hS:subset S xs) :
 subset S ys := by
 induction h with
 | refl => exact hS
 | @next xs ys a hr hp ih =>
   exact ih (stable_survives_step eligible after S xs a hs hS hr)

theorem peels_subset (eligible:Eligible) (after:Blocker)
 (xs ys:List Nat) (h:Peels eligible after xs ys) :
 subset ys xs := by
 induction h with
 | refl => exact fun a ha=>ha
 | @next xs ys a hr hp ih =>
   exact fun y hy=>deletion_subset xs a y (ih y hy)
theorem terminal_unique (eligible:Eligible) (after:Blocker) (xs ys zs:List Nat)
 (hy:Peels eligible after xs ys) (hz:Peels eligible after xs zs)
 (sy:stable eligible after ys) (sz:stable eligible after zs) :
 subset ys zs ∧ subset zs ys := by
 constructor
 · exact stable_survives_all eligible after ys xs zs hz sy
    (peels_subset eligible after xs ys hy)
 · exact stable_survives_all eligible after zs xs ys hy sz
    (peels_subset eligible after xs zs hz)

-- Concrete cyclic three-arc core: a farther than c on germ 0,
-- b farther than a on germ 1, c farther than b on germ 2.
-- d on germ 0 and 3 is newly nearest and scalar.
def eligible (_:Nat) := true
def rel (a b:Nat) : Bool :=
 (a,b)==(0,2) || (a,b)==(1,0) || (a,b)==(2,1) ||
 (a,b)==(0,3) || (a,b)==(2,3)
theorem real_cycle_stable : stable eligible rel [0,1,2] := by
 intro a ha he
 simp at ha
 rcases ha with ha|ha|ha
 · subst a; exact ⟨2,by simp,by decide⟩
 · subst a; exact ⟨0,by simp,by decide⟩
 · subst a; exact ⟨1,by simp,by decide⟩
theorem one_outer_layer_removable : removable eligible rel [0,1,2,3] 3 := by
 refine ⟨by simp,by decide,?_⟩
 intro b hb
 simp at hb
 rcases hb with hb|hb|hb|hb <;> subst b <;> decide
theorem exact_frozen_residue : remove [0,1,2,3] 3=[0,1,2] := by decide

-- Polynomial weight convolution counts the true SU(2) invariant
-- space on four spin-3 old legs and three independent half-spin
-- arclinks (each based at v carries V_0⊕V_1).
def conv (a b:List Nat) : List Nat :=
 (List.range (a.length+b.length-1)).map (fun k=>
  ((List.range a.length).map (fun i=>
    if i≤k then (a[i]?.getD 0)*(b[k-i]?.getD 0) else 0)).sum)
def oldWeights := List.replicate 7 1
def arcWeights := [1,2,1]
def distribution := ([oldWeights,oldWeights,oldWeights,oldWeights,
 arcWeights,arcWeights,arcWeights]).foldl conv [1]
theorem true_invariant_dimension :
 distribution[15]?.getD 0=14172 ∧ distribution[16]?.getD 0=13814 ∧
 (distribution[15]?.getD 0)-(distribution[16]?.getD 0)=358 := by decide +kernel
#print axioms stable_survives_step
#print axioms terminal_unique
#print axioms real_cycle_stable
#print axioms one_outer_layer_removable
#print axioms true_invariant_dimension
end LQG.Geometry.QSDArcParentPeeling

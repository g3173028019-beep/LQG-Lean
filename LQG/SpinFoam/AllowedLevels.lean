import LQG.SpinFoam.TetraAdmissibility

/-! The common intermediate doubled spin ranges from a maximal difference to
a minimal sum, in steps of two. This is a *finite intertwiner* label, even
if the noncompact boost decomposition used elsewhere contains infinite K-types. -/
namespace LQG.SpinFoam.Edge
open Finset
open scoped BigOperators
noncomputable section

def low (a b c d:ℕ) : ℕ := max (max (a-b) (b-a)) (max (c-d) (d-c))
def high (a b c d:ℕ) : ℕ := min (a+b) (c+d)
abbrev Pairs (a b c d:ℕ) :=
  {x : Channel a b × Channel c d // sizeAt a b x.1=sizeAt c d x.2}

theorem count_pairs (a b c d:ℕ) : Fintype.card (Pairs a b c d)=multiplicity a b c d := by
  classical
  rw [Fintype.card_subtype]
  unfold multiplicity
  rw [←Fintype.sum_prod_type (f:=fun x:Channel a b×Channel c d =>
    if sizeAt a b x.1=sizeAt c d x.2 then (1:ℕ) else 0),Finset.sum_boole]
  simp

theorem common_interval (a b c d r:ℕ) :
    admissibleTriple a b r ∧ admissibleTriple c d r ↔
    (a+b+c+d)%2=0 ∧ low a b c d≤r ∧ r≤high a b c d ∧ (high a b c d-r)%2=0 := by
  unfold admissibleTriple low high
  omega

def indexAt (a b r:ℕ) (h:admissibleTriple a b r) : Channel a b :=
  ⟨(a+b-r)/2,by rcases h with ⟨h1,h2,h3,h4⟩;omega⟩

theorem indexAt_size (a b r:ℕ) (h:admissibleTriple a b r) :
    sizeAt a b (indexAt a b r h)=r := by
  unfold indexAt sizeAt
  rcases h with ⟨h1,h2,h3,h4⟩;dsimp;omega

theorem unique_size (a b : ℕ) : Function.Injective (sizeAt a b) := by
  rintro ⟨k,hk⟩ ⟨l,hl⟩ h
  apply Fin.ext
  unfold sizeAt at h;dsimp at *;omega

theorem level_in_range (p : Pairs a b c d) :
    (a+b+c+d)%2=0 ∧ low a b c d ≤ sizeAt a b p.val.1 ∧ sizeAt a b p.val.1≤high a b c d ∧
    (high a b c d-sizeAt a b p.val.1)%2=0 :=
  (common_interval ..).mp ⟨(channel_iff ..).mp ⟨p.val.1,rfl⟩,(channel_iff ..).mp ⟨p.val.2,p.property.symm⟩⟩

def levelPair (a b c d r:ℕ) (h : admissibleTriple a b r ∧ admissibleTriple c d r) : Pairs a b c d :=
  ⟨(indexAt a b r h.1,indexAt c d r h.2),(indexAt_size a b r h.1).trans (indexAt_size c d r h.2).symm⟩

theorem levelPair_size (h : admissibleTriple a b r ∧ admissibleTriple c d r) :
    sizeAt a b (levelPair a b c d r h).val.1=r := indexAt_size a b r h.1 

#print axioms common_interval
#print axioms count_pairs
end
end LQG.SpinFoam.Edge

import LQG.SpinFoam.AllowedLevels

/-! Closed interpolation-free dimension formula. Doubled intermediate labels
are low,low+2,…,high. If the polygon or parity conditions fail, rank is zero. -/
namespace LQG.SpinFoam.Edge
open Finset
open scoped BigOperators
noncomputable section

abbrev CountInterval (a b c d : ℕ) := Fin ((high a b c d-low a b c d)/2+1)
def place (p : Pairs a b c d) : CountInterval a b c d :=
  ⟨(high a b c d-sizeAt a b p.val.1)/2,by
    obtain ⟨_,h1,h2,h3⟩:=level_in_range p
    omega⟩

def nextLevel (a b c d:ℕ) (i:CountInterval a b c d) := high a b c d-2*(i:ℕ)

theorem nextLevel_allowed (h : fourAdmissible a b c d) (i : CountInterval a b c d) :
    admissibleTriple a b (nextLevel a b c d i) ∧ admissibleTriple c d (nextLevel a b c d i) := by
  apply (common_interval ..).mpr
  have hi := i.isLt
  change (i:ℕ)<(high a b c d-low a b c d)/2+1 at hi
  have hLH : low a b c d≤high a b c d := by unfold low high;unfold fourAdmissible at h;omega
  unfold nextLevel
  exact ⟨h.1,by omega⟩

def pickLevel (h : fourAdmissible a b c d) (i : CountInterval a b c d) : Pairs a b c d :=
  levelPair a b c d (nextLevel a b c d i) (nextLevel_allowed h i)

theorem pick_place (h : fourAdmissible a b c d) (p : Pairs a b c d) : pickLevel h (place p)=p := by
  have hp:=level_in_range p
  have hp' : nextLevel a b c d (place p)=sizeAt a b p.val.1 := by
    unfold nextLevel place;dsimp;omega
  have h1 : sizeAt a b (pickLevel h (place p)).val.1=sizeAt a b p.val.1 :=
    (levelPair_size (nextLevel_allowed h (place p))).trans hp'
  exact Subtype.ext (Prod.ext (unique_size a b h1) (unique_size c d (by
    rw [←(pickLevel h (place p)).property,←p.property,h1])))

theorem place_pick (h : fourAdmissible a b c d) (i : CountInterval a b c d) : place (pickLevel h i)=i := by
  apply Fin.ext
  change (high a b c d-sizeAt a b (pickLevel h i).val.1)/2=(i:ℕ)
  rw [show sizeAt a b (pickLevel h i).val.1=nextLevel a b c d i from levelPair_size (nextLevel_allowed h i)]
  have hx:=(common_interval ..).mp (nextLevel_allowed h i)
  have hi:=i.isLt
  change (i:ℕ)<(high a b c d-low a b c d)/2+1 at hi
  have hLH : low a b c d≤high a b c d := by unfold low high;unfold fourAdmissible at h;omega
  unfold nextLevel;omega

def closedRank (a b c d : ℕ) : ℕ :=
  if (a+b+c+d)%2=0 ∧ low a b c d≤high a b c d then (high a b c d-low a b c d)/2+1 else 0

theorem multiplicity_closed (a b c d : ℕ) : multiplicity a b c d=closedRank a b c d := by
  classical
  unfold closedRank
  have HA : fourAdmissible a b c d ↔ (a+b+c+d)%2=0 ∧ low a b c d≤high a b c d := by
    unfold fourAdmissible low high;omega
  split
  · rename_i h
    have H:=HA.mpr h
    let E : Pairs a b c d ≃ CountInterval a b c d := ⟨place,pickLevel H,pick_place H,place_pick H⟩
    rw [←count_pairs,Fintype.card_congr E,Fintype.card_fin]
  · rename_i h
    have hn : ¬0 < multiplicity a b c d := fun hpos => h (HA.mp ((physical_admissibility ..).mp hpos))
    omega

theorem true_edge_rank (s : Spins) :
    Module.finrank ℂ (intertwinerSpace s)=closedRank (s 0) (s 1) (s 2) (s 3) :=
  (tetrahedral_channel_rank s).trans (multiplicity_closed ..)

#print axioms true_edge_rank
end
end LQG.SpinFoam.Edge

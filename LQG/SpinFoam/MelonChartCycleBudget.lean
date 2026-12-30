import LQG.SpinFoam.MelonCycleUnionBudget

/-! Application of the exact cycle union sizes to the actual three
positive cut charts. Each chart uses precisely four triangular
columns and two distinct square columns. A collection of poles thus
has total denominator order at most three times its face union
plus its number of distinct chart variables, rather than the sum
of six independently maximal single-pole orders. -/
namespace LQG.SpinFoam.BulkParity

def sectorCycleIndex (s : Fin 3) (j : Fin 6) : Fin 7 :=
  if j=0 then 0 else if j=1 then 1 else if j=2 then 2 else if j=3 then 3
  else if j=4 then if s=0 then 5 else if s=1 then 6 else 4
  else if s=0 then 6 else if s=1 then 4 else 5

private theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases H with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem fin6_cases (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases H with h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

theorem sector_column_cycle (s : Fin 3) (i j : Fin 6) :
    sectorIncidence s i j=coordinate (simpleCycle (sectorCycleIndex s j)) i := by
  rcases fin3_cases s with rfl|rfl|rfl <;> rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases fin6_cases j with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem sector_cycle_injective (s : Fin 3) {i j : Fin 6}
    (h : sectorCycleIndex s i = sectorCycleIndex s j) : i=j := by
  rcases fin3_cases s with rfl|rfl|rfl <;> rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases fin6_cases j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | exact False.elim ((by decide : sectorCycleIndex _ _ ≠ sectorCycleIndex _ _) h)

def sixIndices : List (Fin 6) := [0,1,2,3,4,5]
theorem six_indices_all (i : Fin 6) : i∈sixIndices := by
  rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def chosenColumns (S : Fin 6→Bool) : List (Fin 6) := sixIndices.filter S

def chosenCycles (s : Fin 3) (S : Fin 6→Bool) : List (Fin 7) :=
  (chosenColumns S).map (sectorCycleIndex s)

theorem chosen_cycle_cover (s : Fin 3) (S : Fin 6→Bool) (i j : Fin 6)
    (hS : S j=true) (hA : sectorIncidence s i j≠0) :
    unionVisit (chosenCycles s S) i=true := by
  have h1 : sectorIncidence s i j=1 := by
    have H:=all_sector_incidence_binary s i j
    omega
  have V : visits (sectorCycleIndex s j) i=true := by
    unfold visits
    rw [←sector_column_cycle,h1];rfl
  have m : sectorCycleIndex s j∈chosenCycles s S := by
    unfold chosenCycles chosenColumns
    apply List.mem_map.mpr
    exact ⟨j,List.mem_filter.mpr ⟨six_indices_all j,hS⟩,rfl⟩
  exact List.any_eq_true.mpr ⟨_,m,V⟩

def combinedPoleOrder (s : Fin 3) (σ : factorChoice 6) (S : Fin 6→Bool) : Nat :=
  selectedCopies σ S+(chosenCycles s S).length

theorem actual_chart_union_budget (s : Fin 3) (σ : factorChoice 6)
    (h : nonzeroChoice 6 (sectorIncidence s) σ) (S : Fin 6→Bool) :
    combinedPoleOrder s σ S ≤ 3*unionSize (chosenCycles s S)+(chosenCycles s S).length := by
  unfold combinedPoleOrder unionSize
  exact Nat.add_le_add_right
    (intersecting_pole_budget (sectorIncidence s) σ h S (unionVisit (chosenCycles s S))
      (chosen_cycle_cover s S)) _

theorem actual_chart_total_order (s : Fin 3) (σ : factorChoice 6)
    (h : nonzeroChoice 6 (sectorIncidence s) σ) (S : Fin 6→Bool) :
    combinedPoleOrder s σ S≤24 := by
  have B := global_budget (sectorIncidence s) σ h S
  have H : (chosenCycles s S).length≤6 := by
    unfold chosenCycles chosenColumns
    rw [List.length_map]
    exact List.length_filter_le _ _
  unfold combinedPoleOrder
  omega

#print axioms sector_column_cycle
#print axioms sector_cycle_injective
#print axioms actual_chart_union_budget
#print axioms actual_chart_total_order
end LQG.SpinFoam.BulkParity

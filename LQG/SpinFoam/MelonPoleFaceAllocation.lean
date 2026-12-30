import LQG.SpinFoam.MelonChartCycleBudget

/-! Distinct representatives of the physical chart cycle columns.
Assign each unavoidable geometric denominator to a different visited
internal face. Every remaining denominator power stems from one of
the three original physical dimension factors on its own visited
face. Thus a nonzero term of the six-cycle chart admits allocation of
every denominator power with no face receiving more than four, rather
than naively charging the entire 24th order to one face. -/
namespace LQG.SpinFoam.BulkParity

def apexRepresentative (j : Fin 4) : Fin 6 :=
  if j=0 then 3 else if j=1 then 1 else if j=2 then 2 else 0

def sectorRepresentative (s : Fin 3) (j : Fin 6) : Fin 6 :=
  if j=0 then 3 else if j=1 then 1 else if j=2 then 2 else if j=3 then 0
  else if j=4 then if s=2 then 4 else 5 else if s=2 then 5 else 4

private theorem fin3cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem fin4cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem fin6cases (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases h with h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

theorem apex_representative_visit (j : Fin 4) :
    apexIncidence (apexRepresentative j) j=1 := by
  rcases fin4cases j with rfl|rfl|rfl|rfl <;> decide

theorem sector_representative_visit (s : Fin 3) (j : Fin 6) :
    sectorIncidence s (sectorRepresentative s j) j=1 := by
  rcases fin3cases s with rfl|rfl|rfl <;>
    rcases fin6cases j with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem apex_representative_injective {j k : Fin 4}
    (h : apexRepresentative j=apexRepresentative k) : j=k := by
  rcases fin4cases j with rfl|rfl|rfl|rfl <;>
    rcases fin4cases k with rfl|rfl|rfl|rfl <;>
    first | rfl | exact False.elim ((by decide : apexRepresentative _ ≠ apexRepresentative _) h)

theorem sector_representative_involutive (s : Fin 3) (i : Fin 6) :
    sectorRepresentative s (sectorRepresentative s i)=i := by
  rcases fin3cases s with rfl|rfl|rfl <;>
    rcases fin6cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem sector_representative_injective (s : Fin 3) {j k : Fin 6}
    (h : sectorRepresentative s j=sectorRepresentative s k) : j=k := by
  have H := congrArg (sectorRepresentative s) h
  simpa only [sector_representative_involutive] using H

def apexExtra (i : Fin 6) : Nat :=
  if i=4 ∨ i=5 then 0 else 1

def coefficientTokens {J : Nat} (σ : factorChoice J) (i : Fin 6) : Nat :=
  selectedAt σ (fun _=>true) i

def apexAllocated (σ : factorChoice 4) (i : Fin 6) :=
  coefficientTokens σ i+apexExtra i

def sectorAllocated (σ : factorChoice 6) (i : Fin 6) :=
  coefficientTokens σ i+1

theorem chosen_factor_budget {J : Nat} (σ : factorChoice J) (i : Fin 6) :
    coefficientTokens σ i≤3 := by
  unfold coefficientTokens selectedAt selectedPick
  cases σ i 0 <;> cases σ i 1 <;> cases σ i 2 <;> simp

theorem apex_face_allocation (σ : factorChoice 4) (i : Fin 6) :
    apexAllocated σ i≤3+apexExtra i := by
  exact Nat.add_le_add_right (chosen_factor_budget σ i) _

theorem sector_face_allocation (σ : factorChoice 6) (i : Fin 6) :
    sectorAllocated σ i≤4 := by
  exact Nat.add_le_add_right (chosen_factor_budget σ i) _

theorem apex_extra_count : sumSix apexExtra=4 := by decide

theorem apex_allocated_total (σ : factorChoice 4) :
    sumSix (apexAllocated σ)=selectedCopies σ (fun _=>true)+4 := by
  have h := apex_extra_count
  unfold apexAllocated coefficientTokens selectedCopies sumSix at *
  dsimp only at *
  omega

theorem sector_allocated_total (σ : factorChoice 6) :
    sumSix (sectorAllocated σ)=selectedCopies σ (fun _=>true)+6 := by
  unfold sectorAllocated coefficientTokens selectedCopies sumSix
  dsimp only
  omega

/-- Physical source of every additional moment factor: it may be
charged to its own face, which necessarily participates in that pole
whenever the selected rational coefficient survives. -/
theorem source_token_visit {J : Nat} (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (i : Fin 6) (p : Fin 3) (j : Fin J)
    (H : σ i p=some j) : A i j≠0 := h i p j H

#print axioms apex_representative_visit
#print axioms sector_representative_visit
#print axioms sector_representative_injective
#print axioms apex_allocated_total
#print axioms sector_allocated_total
end LQG.SpinFoam.BulkParity

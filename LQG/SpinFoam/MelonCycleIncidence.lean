import LQG.SpinFoam.MelonAffineChart

/-! The seven checked complementary-edge cut generators are precisely
the seven simple cycles of the **original** internal K4 face graph:
four triangles and three quadrilaterals. Thus the natural vacuum
Gauss-support fugacities are cycle holonomies (products of three/
four returns), not independent single-face propagators. Every
allowed vacuum label is an integral nonnegative cycle
multiplicity assignment with a canonical normalization. -/
namespace LQG.SpinFoam.BulkParity

def triangleCycle (i : Fin 4) : Labels :=
  opposite (cutEncode ⟨if i=0 then 1 else 0,if i=1 then 1 else 0,
    if i=2 then 1 else 0,if i=3 then 1 else 0,0,0,0⟩)

def quadrilateralCycle (i : Fin 3) : Labels :=
  opposite (cutEncode ⟨0,0,0,0,if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0⟩)

def triangle0 : Labels := ⟨0,0,0,1,1,1⟩
def triangle1 : Labels := ⟨0,1,1,0,0,1⟩
def triangle2 : Labels := ⟨1,0,1,0,1,0⟩
def triangle3 : Labels := ⟨1,1,0,1,0,0⟩

def square0 : Labels := ⟨0,1,1,1,1,0⟩
def square1 : Labels := ⟨1,0,1,1,0,1⟩
def square2 : Labels := ⟨1,1,0,0,1,1⟩

theorem triangle_table :
    triangleCycle 0=triangle0 ∧ triangleCycle 1=triangle1 ∧
    triangleCycle 2=triangle2 ∧ triangleCycle 3=triangle3 := by decide

theorem square_table :
    quadrilateralCycle 0=square0 ∧ quadrilateralCycle 1=square1 ∧
    quadrilateralCycle 2=square2 := by decide

def addLabels (a b : Labels) : Labels :=
  ⟨a.l01+b.l01,a.l02+b.l02,a.l03+b.l03,a.l12+b.l12,a.l13+b.l13,a.l23+b.l23⟩

def scaleLabels (r : Nat) (a : Labels) : Labels :=
  ⟨r*a.l01,r*a.l02,r*a.l03,r*a.l12,r*a.l13,r*a.l23⟩

theorem cycle_relation :
    addLabels (addLabels (addLabels triangle0 triangle1) triangle2) triangle3 =
      addLabels (addLabels square0 square1) square2 := by decide

def vertexDegrees (n : Labels) : Fin 4→Nat := fun i=>
  if i=0 then n.l01+n.l02+n.l03
  else if i=1 then n.l01+n.l12+n.l13
  else if i=2 then n.l02+n.l12+n.l23
  else n.l03+n.l13+n.l23

private theorem four_cases (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases H with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem three_cases' (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases H with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem triangle_visits (i j : Fin 4) :
    vertexDegrees (triangleCycle i) j=if i=j then 0 else 2 := by
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rcases four_cases j with rfl|rfl|rfl|rfl <;> decide

theorem square_visits (i : Fin 3) (j : Fin 4) :
    vertexDegrees (quadrilateralCycle i) j=2 := by
  rcases three_cases' i with rfl|rfl|rfl <;> rcases four_cases j with rfl|rfl|rfl|rfl <;> decide

def cycleExpansion (c : CutCoordinates) : Labels :=
  addLabels (addLabels (addLabels (addLabels (addLabels (addLabels
    (scaleLabels c.a0 triangle0) (scaleLabels c.a1 triangle1))
    (scaleLabels c.a2 triangle2)) (scaleLabels c.a3 triangle3))
    (scaleLabels c.b01 square0)) (scaleLabels c.b02 square1)) (scaleLabels c.b03 square2)

theorem cycle_eq_cut (c : CutCoordinates) : cycleExpansion c=melonLabel c := by
  cases c
  simp [cycleExpansion,addLabels,scaleLabels,triangle0,triangle1,triangle2,triangle3,
    square0,square1,square2,melonLabel,opposite,cutEncode]

theorem normalized_cycle_support (n : Labels) :
    sewnRank vacuumBoundary n=1 ↔
    ∃ c : CutCoordinates, normalized c ∧ cycleExpansion c=n ∧
      ∀ d : CutCoordinates, normalized d → cycleExpansion d=n → d=c := by
  simpa only [cycle_eq_cut] using complete_vacuum_support n

#print axioms triangle_table
#print axioms square_table
#print axioms cycle_relation
#print axioms triangle_visits
#print axioms square_visits
#print axioms cycle_eq_cut
#print axioms normalized_cycle_support
end LQG.SpinFoam.BulkParity

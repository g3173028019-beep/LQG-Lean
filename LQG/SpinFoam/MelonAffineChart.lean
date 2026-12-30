import LQG.SpinFoam.MelonCutIncidence

/-! Exact affine exponent map of the three unbounded pair sectors of
the vacuum melon support. Each variable affects its cut's faces with
coefficient 0 or 1, and the positive pair coordinate contributes its
unit offset on four faces. This permits a genuine product of
independent polynomial geometric moments, without replacing the six
original physical spin labels by independent dummy variables. -/
namespace LQG.SpinFoam.BulkParity

def fourWeight (x : Fin 4→Nat) : SingletonWeights := ⟨x 0,x 1,x 2,x 3⟩
def sixWeight (x : Fin 6→Nat) : SingletonWeights := ⟨x 0,x 1,x 2,x 3⟩

def apexLabels (x : Fin 4→Nat) : Labels := labelFromChart (fourWeight x,none)
def sectorLabels (s : Fin 3) (x : Fin 6→Nat) : Labels := labelFromChart (sixWeight x,some (s,x 4,x 5))

def pulse (N : Nat) (j : Fin N) (k : Fin N) : Nat := if j=k then 1 else 0

def apexIncidence (i : Fin 6) (j : Fin 4) : Nat :=
  coordinate (apexLabels (pulse 4 j)) i

def sectorOffset (s : Fin 3) (i : Fin 6) : Nat := coordinate (sectorLabels s (fun _=>0)) i

def sectorIncidence (s : Fin 3) (i : Fin 6) (j : Fin 6) : Nat :=
  coordinate (sectorLabels s (pulse 6 j)) i-sectorOffset s i

def dot4 (A x : Fin 4→Nat) := A 0*x 0+A 1*x 1+A 2*x 2+A 3*x 3
def dot6 (A x : Fin 6→Nat) := A 0*x 0+A 1*x 1+A 2*x 2+A 3*x 3+A 4*x 4+A 5*x 5

private theorem six_cases (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  have E : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases E with h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

private theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have E : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases E with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem v0 : (0:Fin 6).val=0 := rfl
private theorem v1 : (1:Fin 6).val=1 := rfl
private theorem v2 : (2:Fin 6).val=2 := rfl
private theorem v3 : (3:Fin 6).val=3 := rfl
private theorem v4 : (4:Fin 6).val=4 := rfl
private theorem v5 : (5:Fin 6).val=5 := rfl
private theorem w0 : (0:Fin 3).val=0 := rfl
private theorem w1 : (1:Fin 3).val=1 := rfl
private theorem w2 : (2:Fin 3).val=2 := rfl

theorem apex_affine (x : Fin 4→Nat) (i : Fin 6) :
    coordinate (apexLabels x) i = dot4 (apexIncidence i) x := by
  rcases six_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [apexLabels,fourWeight,labelFromChart,melonLabel,composeCuts,pairsFromChart,
      opposite,cutEncode,coordinate,dot4,apexIncidence,pulse,v0,v1,v2,v3,v4,v5] <;> omega

theorem sector_affine (s : Fin 3) (x : Fin 6→Nat) (i : Fin 6) :
    coordinate (sectorLabels s x) i = sectorOffset s i+dot6 (sectorIncidence s i) x := by
  rcases three_cases s with rfl|rfl|rfl <;>
    rcases six_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [sectorLabels,sixWeight,labelFromChart,melonLabel,composeCuts,pairsFromChart,
      opposite,cutEncode,coordinate,dot6,sectorIncidence,sectorOffset,pulse,v0,v1,v2,v3,v4,v5,w0,w1,w2] <;> omega

theorem offset_binary (s : Fin 3) (i : Fin 6) : sectorOffset s i≤1 := by
  rcases three_cases s with rfl|rfl|rfl <;> rcases six_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem all_sector_incidence_binary (s : Fin 3) (i j : Fin 6) : sectorIncidence s i j≤1 := by
  rcases three_cases s with rfl|rfl|rfl <;> rcases six_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases six_cases j with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def sumSix (f : Fin 6→Nat) : Nat := f 0+f 1+f 2+f 3+f 4+f 5

theorem apex_column_count (j : Fin 4) :
    sumSix (fun i=>apexIncidence i j)=3 := by
  have E : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases E with h|h|h|h
  · have H : j=0 := Fin.ext h;rw [H];decide
  · have H : j=1 := Fin.ext h;rw [H];decide
  · have H : j=2 := Fin.ext h;rw [H];decide
  · have H : j=3 := Fin.ext h;rw [H];decide

theorem offset_count (s : Fin 3) : sumSix (sectorOffset s)=4 := by
  rcases three_cases s with rfl|rfl|rfl <;> decide

theorem sector_column_count (s : Fin 3) (j : Fin 6) :
    sumSix (fun i=>sectorIncidence s i j)=if j.val<4 then 3 else 4 := by
  rcases three_cases s with rfl|rfl|rfl <;> rcases six_cases j with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms apex_column_count
#print axioms sector_column_count
#print axioms apex_affine
#print axioms sector_affine
#print axioms all_sector_incidence_binary
end LQG.SpinFoam.BulkParity

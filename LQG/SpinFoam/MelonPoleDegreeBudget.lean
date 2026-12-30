import LQG.SpinFoam.MelonAffineChart

/-! Pole-degree budget of the eighteen linear physical dimension
factors after the rank-supported spin reindexing. Each of six true
internal labels contributes exactly three copies of its dimension.
A nonzero coefficient in the finite expansion can choose a chart
variable only on a face it crosses. Thus a triangle cut can receive
at most nine moment powers (pole denominator order at most ten),
a square at most twelve (order at most thirteen); on intersecting
poles these budgets cannot simply be added independently because
the original eighteen factors are shared. -/
namespace LQG.SpinFoam.BulkParity

def factorChoice (J : Nat) := Fin 6→Fin 3→Option (Fin J)

def pick (J : Nat) (σ : factorChoice J) (i : Fin 6) (p : Fin 3) (j : Fin J) : Nat :=
  if σ i p=some j then 1 else 0

def copiesAt (J : Nat) (σ : factorChoice J) (i : Fin 6) (j : Fin J) : Nat :=
  pick J σ i 0 j+pick J σ i 1 j+pick J σ i 2 j

def totalCopies (J : Nat) (σ : factorChoice J) (j : Fin J) : Nat :=
  sumSix (fun i=>copiesAt J σ i j)

def nonzeroChoice (J : Nat) (A : Fin 6→Fin J→Nat) (σ : factorChoice J) : Prop :=
  ∀i p j,σ i p=some j→A i j≠0

theorem one_pick_bound (J : Nat) (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (i : Fin 6) (p : Fin 3) (j : Fin J) :
    pick J σ i p j≤A i j := by
  unfold pick
  by_cases H : σ i p=some j
  · have N:=h i p j H
    rw [ite_eq_left H];omega
  · rw [ite_eq_right H];omega

theorem face_budget (J : Nat) (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (i : Fin 6) (j : Fin J) :
    copiesAt J σ i j≤3*A i j := by
  have h0:=one_pick_bound J A σ h i 0 j
  have h1:=one_pick_bound J A σ h i 1 j
  have h2:=one_pick_bound J A σ h i 2 j
  unfold copiesAt
  omega

theorem whole_column_budget (J : Nat) (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (j : Fin J) :
    totalCopies J σ j≤3*sumSix (fun i=>A i j) := by
  have h0:=face_budget J A σ h 0 j
  have h1:=face_budget J A σ h 1 j
  have h2:=face_budget J A σ h 2 j
  have h3:=face_budget J A σ h 3 j
  have h4:=face_budget J A σ h 4 j
  have h5:=face_budget J A σ h 5 j
  unfold totalCopies sumSix
  dsimp only
  omega

theorem singleton_pole_order (σ : factorChoice 4) (h : nonzeroChoice 4 apexIncidence σ) (j : Fin 4) :
    totalCopies 4 σ j+1≤10 := by
  have H:=whole_column_budget 4 apexIncidence σ h j
  rw [apex_column_count j] at H
  omega

theorem positive_sector_pole_order (s : Fin 3) (σ : factorChoice 6)
    (h : nonzeroChoice 6 (sectorIncidence s) σ) (j : Fin 6) :
    totalCopies 6 σ j+1≤if j.val<4 then 10 else 13 := by
  have H:=whole_column_budget 6 (sectorIncidence s) σ h j
  rw [sector_column_count s j] at H
  by_cases hJ:j.val<4
  · rw [ite_eq_left hJ] at H ⊢;omega
  · rw [ite_eq_right hJ] at H ⊢;omega

def selectedPick {J : Nat} (σ : factorChoice J) (S : Fin J→Bool)
    (i : Fin 6) (p : Fin 3) : Nat :=
  match σ i p with
  | none=>0
  | some j=>if S j then 1 else 0

def selectedAt {J : Nat} (σ : factorChoice J) (S : Fin J→Bool) (i : Fin 6) : Nat :=
  selectedPick σ S i 0+selectedPick σ S i 1+selectedPick σ S i 2

def selectedCopies {J : Nat} (σ : factorChoice J) (S : Fin J→Bool) : Nat :=
  sumSix (selectedAt σ S)

def trueBit (b : Bool) : Nat := if b then 1 else 0

theorem union_pick_budget {J : Nat} (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (S : Fin J→Bool) (U : Fin 6→Bool)
    (cover : ∀i j,S j=true→A i j≠0→U i=true) (i : Fin 6) (p : Fin 3) :
    selectedPick σ S i p≤trueBit (U i) := by
  unfold selectedPick
  cases H:σ i p with
  | none => simp
  | some j =>
    by_cases g:S j=true
    · have U1:=cover i j g (h i p j H)
      simp [g,trueBit,U1]
    · have g0:S j=false:=by cases HJ:S j <;> simp_all
      simp [g0,trueBit]

theorem union_face_budget {J : Nat} (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (S : Fin J→Bool) (U : Fin 6→Bool)
    (cover : ∀i j,S j=true→A i j≠0→U i=true) (i : Fin 6) :
    selectedAt σ S i≤3*trueBit (U i) := by
  have h0:=union_pick_budget A σ h S U cover i 0
  have h1:=union_pick_budget A σ h S U cover i 1
  have h2:=union_pick_budget A σ h S U cover i 2
  unfold selectedAt
  omega

theorem intersecting_pole_budget {J : Nat} (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (S : Fin J→Bool) (U : Fin 6→Bool)
    (cover : ∀i j,S j=true→A i j≠0→U i=true) :
    selectedCopies σ S≤3*sumSix (fun i=>trueBit (U i)) := by
  have h0:=union_face_budget A σ h S U cover 0
  have h1:=union_face_budget A σ h S U cover 1
  have h2:=union_face_budget A σ h S U cover 2
  have h3:=union_face_budget A σ h S U cover 3
  have h4:=union_face_budget A σ h S U cover 4
  have h5:=union_face_budget A σ h S U cover 5
  unfold selectedCopies sumSix
  dsimp only
  omega

theorem global_budget {J : Nat} (A : Fin 6→Fin J→Nat) (σ : factorChoice J)
    (h : nonzeroChoice J A σ) (S : Fin J→Bool) : selectedCopies σ S≤18 := by
  simpa [sumSix,trueBit] using intersecting_pole_budget A σ h S (fun _=>true) (fun _ _ _ _=>rfl)

#print axioms singleton_pole_order
#print axioms positive_sector_pole_order
#print axioms intersecting_pole_budget
#print axioms global_budget
end LQG.SpinFoam.BulkParity

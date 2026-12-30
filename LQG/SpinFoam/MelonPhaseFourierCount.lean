import LQG.SpinFoam.MelonAffineChart

/-! Exact physical dimension-factor budget and integer chart shells
for nonstationary phase summability. The original six doubled spins
are affine 0/1 forms in four apex or six positive-sector coordinates.
Every face meets two triangular columns and at most two square
columns. If all chart labels ≤M, each true spin dimension ≤4(M+1),
and the full cubic six-face normalization ≤[4(M+1)]^18. The shell
with max coordinate M has at most (M+1)^6 distinct tuples. -/
namespace LQG.SpinFoam.BulkParity

private theorem all_six (i : Fin 6) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases H with h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

private theorem all_three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases H with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem apex_row_count (i : Fin 6) :
    apexIncidence i 0+apexIncidence i 1+apexIncidence i 2+apexIncidence i 3=2 := by
  rcases all_six i with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem sector_row_count_bound (s : Fin 3) (i : Fin 6) :
    sumSix (sectorIncidence s i)≤4 := by
  rcases all_three s with rfl|rfl|rfl <;>
    rcases all_six i with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem apex_max_label (x : Fin 4→Nat) (M : Nat) (h : ∀j,x j≤M) (i : Fin 6) :
    coordinate (apexLabels x) i≤2*M := by
  rw [apex_affine]
  have A0:=Nat.mul_le_mul_left (apexIncidence i 0) (h 0)
  have A1:=Nat.mul_le_mul_left (apexIncidence i 1) (h 1)
  have A2:=Nat.mul_le_mul_left (apexIncidence i 2) (h 2)
  have A3:=Nat.mul_le_mul_left (apexIncidence i 3) (h 3)
  have T:dot4 (apexIncidence i) x≤
      (apexIncidence i 0+apexIncidence i 1+apexIncidence i 2+apexIncidence i 3)*M := by
    unfold dot4
    simp only [Nat.add_mul]
    omega
  rwa [apex_row_count] at T

theorem sector_max_label (s : Fin 3) (x : Fin 6→Nat) (M : Nat)
    (h : ∀j,x j≤M) (i : Fin 6) :
    coordinate (sectorLabels s x) i≤1+4*M := by
  rw [sector_affine]
  have A0:=Nat.mul_le_mul_left (sectorIncidence s i 0) (h 0)
  have A1:=Nat.mul_le_mul_left (sectorIncidence s i 1) (h 1)
  have A2:=Nat.mul_le_mul_left (sectorIncidence s i 2) (h 2)
  have A3:=Nat.mul_le_mul_left (sectorIncidence s i 3) (h 3)
  have A4:=Nat.mul_le_mul_left (sectorIncidence s i 4) (h 4)
  have A5:=Nat.mul_le_mul_left (sectorIncidence s i 5) (h 5)
  have T : dot6 (sectorIncidence s i) x≤sumSix (sectorIncidence s i)*M := by
    unfold dot6 sumSix
    simp only [Nat.add_mul]
    omega
  have S:=Nat.mul_le_mul_right M (sector_row_count_bound s i)
  have C:=offset_binary s i
  omega

def cubicFaceWeight (n : Labels) : Nat :=
  (coordinate n 0+1)^3*(coordinate n 1+1)^3*(coordinate n 2+1)^3*
    (coordinate n 3+1)^3*(coordinate n 4+1)^3*(coordinate n 5+1)^3

theorem cubic_face_budget (n : Labels) (B : Nat) (h : ∀i,coordinate n i+1≤B) :
    cubicFaceWeight n≤B^18 := by
  unfold cubicFaceWeight
  have H (i : Fin 6) := Nat.pow_le_pow_left (h i) 3
  have T:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (H 0) (H 1)) (H 2)) (H 3)) (H 4)) (H 5)
  have E:B^3*B^3*B^3*B^3*B^3*B^3=B^18 := by
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  rwa [E] at T

theorem physical_apex_weight_budget (x : Fin 4→Nat) (M : Nat) (h:∀j,x j≤M) :
    cubicFaceWeight (apexLabels x)≤(4*(M+1))^18 :=
  cubic_face_budget _ _ (fun i=>by have A:=apex_max_label x M h i;omega)

theorem physical_sector_weight_budget (s : Fin 3) (x : Fin 6→Nat) (M : Nat)
    (h:∀j,x j≤M) :
    cubicFaceWeight (sectorLabels s x)≤(4*(M+1))^18 :=
  cubic_face_budget _ _ (fun i=>by have A:=sector_max_label s x M h i;omega)

/-- Explicit chart box: no finite type cardinality assumptions. -/
def phaseBox (M : Nat) : Nat→List (List Nat)
  | 0=>[[]]
  | d+1=>(List.range (M+1)).flatMap (fun i=>(phaseBox M d).map (fun xs=>i::xs))

theorem list_length_flatMap_const {A B : Type} (xs : List A) (f : A→List B)
    (c : Nat) (h:∀x∈xs,(f x).length=c) :
    (xs.flatMap f).length=xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [h x (List.mem_cons_self ..),ih (fun y hy=>h y (List.mem_cons_of_mem _ hy)),Nat.succ_mul]
    omega

theorem phase_box_count (M d : Nat) : (phaseBox M d).length=(M+1)^d := by
  induction d with
  | zero => simp [phaseBox]
  | succ d ih =>
    rw [phaseBox,list_length_flatMap_const _ _ ((M+1)^d) (fun i _=>by simp only [List.length_map,ih]),
      List.length_range,Nat.pow_succ,Nat.mul_comm]

theorem phase_box_membership (M d : Nat) (xs : List Nat) :
    xs∈phaseBox M d ↔ xs.length=d ∧ ∀j∈xs,j≤M := by
  induction d generalizing xs with
  | zero =>
    simp only [phaseBox,List.mem_cons,List.not_mem_nil,or_false,List.length_eq_zero_iff]
    constructor
    · intro h;subst xs;simp
    · exact And.left
  | succ d ih =>
    rw [phaseBox,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,hx⟩
      obtain ⟨ys,hy,rfl⟩:=List.mem_map.mp hx
      have H:=ih ys |>.mp hy
      rw [List.mem_range] at hi
      refine ⟨by simp [H.1],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|Hj
      · omega
      · exact H.2 j Hj
    · rintro ⟨H,B⟩
      cases xs with
      | nil => simp at H
      | cons i ys =>
        have I:=B i (List.mem_cons_self ..)
        refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨ys,?_,rfl⟩⟩
        exact (ih ys).mpr ⟨by simpa using H,fun j hj=>B j (List.mem_cons_of_mem _ hj)⟩

theorem chart_coordinate_list_mem (M d : Nat) (x : Fin d→Nat) (h:∀j,x j≤M) :
    List.ofFn x∈phaseBox M d := by
  apply (phase_box_membership M d _).mpr
  refine ⟨List.length_ofFn,?_⟩
  intro j hj
  obtain ⟨i,E⟩:=List.mem_ofFn.mp hj
  rw [←E]
  exact h i

def phaseShell (M d : Nat) : List (List Nat) :=
  (phaseBox M d).filter (fun xs=>xs.any (fun m=>m=M))

theorem phase_shell_bound (M d : Nat) :
    (phaseShell M d).length≤(M+1)^d := by
  unfold phaseShell
  rw [←phase_box_count M d]
  exact List.length_filter_le _ _

theorem chart_max_shell_count (M d : Nat) (hd:d≤6) :
    (phaseShell M d).length≤(M+1)^6 := by
  exact Nat.le_trans (phase_shell_bound M d) (Nat.pow_le_pow_right (by omega) hd)

#print axioms apex_row_count
#print axioms sector_row_count_bound
#print axioms physical_sector_weight_budget
#print axioms phase_box_count
#print axioms phase_box_membership
#print axioms chart_max_shell_count
end LQG.SpinFoam.BulkParity

import LQG.Phenomenology.HorizonPressureRoot

/-! # All-spin bounded-area vacuum multiplicity
The cutoff is on the *real physical area*, not on a rounded or equally
spaced model. Ordered punctures have label a=1,...,k, area
u√(a(a+2)), and every internal truncated-fusion channel is retained.
A well-founded natural measure is used only for termination; it does
not replace the real area test. The empty list contributes one vacuum.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real
open scoped BigOperators
noncomputable section

def maxStep (k : ℕ) (u : ℝ) := u*((k:ℝ)+2)

theorem area_lower {u : ℝ} (hu : 0<u) (j : ℕ) : u≤colorArea u (j+1) := by
  unfold colorArea
  conv_lhs => rw [←mul_one u]
  apply mul_le_mul_of_nonneg_left _ hu.le
  have h : (1:ℝ)≤↑(j+1:ℕ) := by exact_mod_cast (show 1≤j+1 by omega)
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ((j:ℝ)+1-1)]

theorem area_upper {u : ℝ} (hu : 0<u) {k a : ℕ} (ha : a≤k) :
    colorArea u a≤maxStep k u := by
  unfold colorArea maxStep
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [Real.sqrt_le_left (by positivity)]
  have hh : (a:ℝ)≤k := by exact_mod_cast ha
  nlinarith [sq_le_sq' (show -((k:ℝ)+2)≤(a:ℝ)+1 by linarith [Nat.cast_nonneg a (α:=ℝ),Nat.cast_nonneg k (α:=ℝ)]) (by linarith : (a:ℝ)+1≤(k:ℝ)+2)]

theorem budget_decreases {u A : ℝ} (hu : 0<u) {j : ℕ} (h : colorArea u (j+1)≤A) :
    ⌊(A-colorArea u (j+1))/u⌋₊ < ⌊A/u⌋₊ := by
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  rw [Nat.cast_succ]
  have hh:=Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hu.le)
  have hu' := area_lower hu j
  calc
    _ ≤ (A-colorArea u (j+1))/u + 1 := by linarith
    _ ≤ A/u := by rw [←div_self hu.ne',←add_div];exact div_le_div_of_nonneg_right (by linarith) hu.le

/-- Unrestricted number of ordered colored punctures with total area
at most A and any admissible internal charges, ending at the vacuum. -/
def micro (k : ℕ) (u : ℝ) (hu : 0<u) (A : ℝ) (c : ℕ) : ℕ :=
  if 0≤A then
    (if c=0 then 1 else 0)+
    ∑i ∈ Finset.range k, ∑j ∈ Finset.range (width k (i+1) c+1),
      if he : colorArea u (i+1)≤A then
        micro k u hu (A-colorArea u (i+1)) (output (i+1) c j)
      else 0
  else 0
termination_by ⌊A/u⌋₊
decreasing_by exact budget_decreases hu he

def edgeSum (k c : ℕ) (f : ℕ→ℕ→ℝ) :=
  ∑i ∈ Finset.range k,∑j ∈ Finset.range (width k (i+1) c+1),f (i+1) (output (i+1) c j)

theorem micro_step (k : ℕ) {u A : ℝ} (hu : 0<u) (hA : 0≤A) (c : ℕ) :
    (micro k u hu A c:ℝ)=(if c=0 then 1 else 0)+edgeSum k c
      (fun a d=>if colorArea u a≤A then (micro k u hu (A-colorArea u a) d:ℝ) else 0) := by
  rw [micro,ite_eq_left hA]
  unfold edgeSum
  push_cast
  simp

theorem edge_mono {k c : ℕ} (hc : c≤k) {f g : ℕ→ℕ→ℝ}
    (h : ∀a,0<a→a≤k→∀d,d≤k→f a d≤g a d) : edgeSum k c f≤edgeSum k c g := by
  apply Finset.sum_le_sum
  intro i hi
  have hi':=Finset.mem_range.mp hi
  apply Finset.sum_le_sum
  intro j hj
  have hj':=Finset.mem_range.mp hj
  exact h _ (by omega) (by omega) _ (output_valid (by omega) hc (by omega))

theorem edge_number_lower (k c : ℕ) : (k:ℝ)≤edgeSum k c (fun _ _=>1) := by
  unfold edgeSum
  calc
    (k:ℝ)=∑i ∈ Finset.range k,1 := by simp
    _≤_ := by apply Finset.sum_le_sum;intro i _;simp

theorem critical_balance (k c : ℕ) (hc : c≤k) (u β : ℝ) (hr : pressure k u 0 β=1)
    (K A : ℝ) : edgeSum k c (fun a d=>K*exp (β*(A-colorArea u a))*mode k 0 d)
      = K*exp (β*A)*mode k 0 c := by
  have h:=transfer_mode k (boltzmann u β) hc (Nat.zero_le k)
  change _=pressure k u 0 β*mode k 0 c at h
  rw [hr,one_mul] at h
  conv_rhs=>rw [←h]
  unfold edgeSum transfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [boltzmann,show β*(A-colorArea u (i+1))=β*A+(-β*colorArea u (i+1)) by ring,
    exp_add]
  ring

theorem mode_floor (k : ℕ) : ∃ m : ℝ,0<m ∧ ∀c,c≤k→m≤mode k 0 c := by
  let s:=Finset.range (k+1)
  have h0 : s.Nonempty:=⟨0,by simp [s]⟩
  obtain ⟨v,hv,hm⟩:=Finset.exists_min_image s (mode k 0) h0
  have hv' := Finset.mem_range.mp hv
  refine ⟨_,ground_mode (by omega : v≤k),?_⟩
  intro c hc
  exact hm c (Finset.mem_range.mpr (by omega))

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.micro_step
#print axioms LQG.Phenomenology.Horizon.AllSpin.critical_balance

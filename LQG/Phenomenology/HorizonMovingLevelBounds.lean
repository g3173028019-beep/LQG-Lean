import LQG.Phenomenology.HorizonFixedLevelAreaLaw
import LQG.Phenomenology.HorizonCriticalLevelLimit

/-! # Uniform comparison of actual microcanonical counts as level varies
A closed fusion path allowed at level k is also allowed at any larger
level, for precisely the same area budget. At inverse area above the
classical critical value the ground-state character gives a normalized
exponential barrier independent of k, including *all* spins and all
puncture numbers. These estimates are not bounds on a single color
nor an exchange of two asymptotic expansions.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real
open scoped BigOperators
noncomputable section

theorem edge_level_mono {k l c:ℕ} (hl:k≤l) (hc:c≤k) {f g:ℕ→ℕ→ℝ}
    (hg:∀a d,0≤g a d) (h:∀a,0<a→a≤k→∀d,d≤k→f a d≤g a d) :
    edgeSum k c f≤edgeSum l c g := by
  apply (edge_mono hc h).trans
  unfold edgeSum
  have hw (a) : width k a c≤width l a c:=by unfold width;omega
  calc
    _ ≤ ∑i ∈ Finset.range k,∑j ∈ Finset.range (width l (i+1) c+1),g (i+1) (output (i+1) c j):=by
      apply Finset.sum_le_sum;intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right (hw (i+1)) 1)) (fun j _ _=>hg ..)
    _ ≤ _ :=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
      (fun i _ _=>Finset.sum_nonneg (fun j _=>hg ..))

theorem micro_level_mono {k l:ℕ} (hl:k≤l) {u:ℝ} (hu:0<u) (A:ℝ) (hA:0≤A) (c:ℕ) (hc:c≤k) :
    (micro k u hu A c:ℝ)≤micro l u hu A c := by
  generalize hm: ⌊A/u⌋₊=m
  induction m using Nat.strong_induction_on generalizing A c with
  | ind m ih =>
    rw [micro_step k hu hA,micro_step l hu hA]
    apply add_le_add_right
    apply edge_level_mono hl hc
    · intro a d;split <;> positivity
    · intro a ha hak d hd
      cases a with
      | zero=>omega
      | succ j=>
        by_cases hp:colorArea u (j+1)≤A
        · simp only [ite_eq_left hp]
          exact ih _ ((budget_decreases hu hp).trans_le hm.le) _ (sub_nonneg.mpr hp) _ hd rfl
        · simp [hp]

theorem pressure_le_classic (k:ℕ) {u β:ℝ} (hu:0<u) (hb:0<β) :
    pressure k u 0 β≤classicalPressure u β := by
  unfold pressure eigenColor classicalPressure
  calc
    _ ≤ ∑j ∈ Finset.range k,classicalTerm u β j:=by
      apply Finset.sum_le_sum;intro j _
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have h:=(le_abs_self (character k 0 (j+1))).trans (qdim_linear_bound k (j+1))
      push_cast at h;linarith
    _ ≤ _ :=(classic_summable hu hb).sum_le_tsum _ (fun j _=>(classic_pos u β j).le)

theorem normalized_transfer (k c : ℕ) (hc:c≤k) (u β K A:ℝ) :
    edgeSum k c (fun a d=>K*exp (β*(A-colorArea u a))*character k 0 d)
      = pressure k u 0 β*(K*exp (β*A)*character k 0 c) := by
  let s:=sin (phase k 1)
  have hs:s≠0:=(mode_sine_pos (k:=k) (d:=0) (by omega)).ne'
  have h:=transfer_mode k (boltzmann u β) hc (Nat.zero_le k)
  change _=pressure k u 0 β*mode k 0 c at h
  have hR : pressure k u 0 β*(K*exp (β*A)*character k 0 c)=(K*exp (β*A)/s)*(pressure k u 0 β*mode k 0 c):=by
    unfold character;dsimp only [s];simp only [Nat.zero_add];ring
  rw [hR,←h]
  unfold edgeSum transfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [boltzmann,show β*(A-colorArea u (i+1))=β*A+(-β*colorArea u (i+1)) by ring,exp_add]
  unfold character;simp only [Nat.zero_add];dsimp only [s];ring

theorem uniform_cold_bound {u β:ℝ} (hu:0<u) (hb:0<β) (hP:classicalPressure u β<1)
    (k:ℕ) (A:ℝ) (hA:0≤A) (c:ℕ) (hc:c≤k) :
    (micro k u hu A c:ℝ)≤(1-classicalPressure u β)⁻¹*exp (β*A)*character k 0 c := by
  let P:=classicalPressure u β;let K:=(1-P)⁻¹
  have hK:0<K:=inv_pos.mpr (sub_pos.mpr hP)
  have hp:=pressure_le_classic k hu hb
  have hK1: (1-P)*K=1:=mul_inv_cancel₀ (sub_ne_zero.mpr hP.ne')
  generalize hm: ⌊A/u⌋₊=m
  induction m using Nat.strong_induction_on generalizing A c with
  | ind m ih =>
    rw [micro_step k hu hA]
    have hmom:=edge_mono hc (f:=fun a d=>if colorArea u a≤A then (micro k u hu (A-colorArea u a) d:ℝ) else 0)
      (g:=fun a d=>K*exp (β*(A-colorArea u a))*character k 0 d) (by
      intro a ha hak d hd
      cases a with
      | zero=>omega
      | succ j=>
        by_cases hp':colorArea u (j+1)≤A
        · rw [ite_eq_left hp'];exact ih _ ((budget_decreases hu hp').trans_le hm.le) _ (sub_nonneg.mpr hp') _ hd rfl
        · rw [ite_eq_right hp'];exact (mul_pos (mul_pos hK (exp_pos _)) (char_ground_pos hd)).le)
    rw [normalized_transfer k c hc] at hmom
    have hupp:=hmom.trans (mul_le_mul_of_nonneg_right hp
      (mul_nonneg (mul_nonneg hK.le (exp_pos _).le) (char_ground_pos hc).le))
    have hR : (if c=0 then (1:ℝ) else 0)≤(1-P)*(K*exp (β*A)*character k 0 c):=by
      by_cases he:c=0
      · subst c
        have hz:character k 0 0=1:=by simp [character,mode,(mode_sine_pos (k:=k) (d:=0) (by omega)).ne']
        rw [ite_eq_left rfl,hz,mul_one,←mul_assoc,hK1,one_mul]
        exact one_le_exp (mul_nonneg hb.le hA)
      · rw [ite_eq_right he];exact (mul_pos (sub_pos.mpr hP) (mul_pos (mul_pos hK (exp_pos _)) (char_ground_pos hc))).le
    change _≤K*exp (β*A)*character k 0 c
    dsimp only [P] at hR
    linarith

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.micro_level_mono
#print axioms LQG.Phenomenology.Horizon.AllSpin.uniform_cold_bound

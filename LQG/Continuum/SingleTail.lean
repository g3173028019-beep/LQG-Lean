import LQG.Continuum.OccupationTail
import LQG.Continuum.UniformGap
/-! Single-quantum bound for arbitrarily high spins in the original finite
Casimir-cut ensemble. Unlike a triple-insertion estimate, it controls even the
first strand of each high mode, a necessary step before summing over modes. -/
noncomputable section
open scoped BigOperators
open LQG.Continuum.HanFace
namespace LQG.Continuum.Transfer

theorem wt_pos {D:ℕ} {l:ℝ} (hl:0<l) (d:Raw D) : 0<wt l d := by
  unfold wt; apply Finset.prod_pos; intro i _; positivity

theorem event_nonneg {A:ℕ} {l:ℝ} (hl:0<l) (d:Raw A) : 0≤event l d :=
  Finset.sum_nonneg (fun n _ => (positive_weight hl n).le)

theorem compare_packets {A:ℕ} {l:ℝ} (hl:0<l) (s t:Raw A)
    (ht:0<cost t) (hc:cost t≤cost s) :
    wt l t*event l s ≤ wt l s*event l t := by
  by_cases hs : cost s≤A
  · rw [actual_event _ _ (ht.trans_le hc),actual_event _ _ ht,
      event_translate l A s hs,event_translate l A t (hc.trans hs)]
    have h : (∑ n ∈ boxes A (A-cost s), wt l n) ≤ ∑ n ∈ boxes A (A-cost t), wt l n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn; apply mem_boxes.mpr
        have hh := mem_boxes.mp hn
        omega
      · intro n _ _; exact (wt_pos hl n).le
    have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (wt_pos hl t).le (wt_pos hl s).le)
    simpa [mul_left_comm,mul_assoc,mul_comm] using hh
  · rw [event_above_cap l s (by omega),mul_zero]
    exact mul_nonneg (wt_pos hl s).le (event_nonneg hl t)

/-- Replace any number of high-spin strands by as many spin-half strands as
fit into the same Casimir budget. No cost-divisibility assumption is left. -/
theorem floor_tail {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (i:Fin A) (hi:1 ≤ i.val)
    (q:ℕ) (hq:0<q) : tail l i q ≤
     (l*((i.val:ℝ)+2)^2)^q/(4*l)^((cas (i.val+1)*q)/3) := by
  let z : Fin A := ⟨0,by omega⟩
  let E := cas (i.val+1)
  have hE : 3≤E := by dsimp [E,cas]; nlinarith
  have hB : 3≤ E*q := hE.trans (Nat.le_mul_of_pos_right E hq)
  have ht : cost (block z (E*q/3)) = (E*q/3)*3 := by simp [block_cost,z,cas]
  have hs : cost (block i q) = E*q := by simp [block_cost,E,mul_comm]
  have h := compare_packets hl (block i q) (block z (E*q/3))
    (by rw [ht]; omega) (by rw [ht,hs];omega)
  rw [block_weight,block_weight] at h
  norm_num [z] at h
  have hh : (4*l)^(E*q/3)*event l (block i q) ≤
      (l*((i.val:ℝ)+2)^2)^q * event l (block z (E*q/3)) := by
    simpa [z,mul_comm l 4] using h
  have ht' := (div_le_one (positive_partition hl hA)).mp (tail_le_one hA hl z (E*q/3))
  unfold tail
  apply (div_le_div_iff₀ (positive_partition hl hA) (by positivity)).2
  calc _ = (4*l)^(E*q/3)*event l (block i q) := mul_comm ..
       _ ≤ _ := hh
       _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)

private theorem log_floor {z w δ:ℝ} {E q:ℕ} (hz:1≤z) (hw:0<w)
    (hg:Real.log w ≤ (Real.log z/3-δ)*(E:ℝ)) :
    w^q/z^(E*q/3) ≤ z * Real.exp (-δ*(E:ℝ)*(q:ℝ)) := by
  have hz0 : 0<z := lt_of_lt_of_le zero_lt_one hz
  have hcut : E*q < 3*(E*q/3+1) := by omega
  have he : (E:ℝ)*(q:ℝ) < 3*(((E*q/3:ℕ):ℝ)+1) := by exact_mod_cast hcut
  have hf := mul_le_mul_of_nonneg_right he.le (Real.log_nonneg hz)
  have hh := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg q : 0≤(q:ℝ))
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hz0.ne' (Real.exp_pos _).ne',Real.log_exp, Real.log_pow,Real.log_pow]
  nlinarith

/-- A single positive gap and the true Casimir give a simultaneous bound for
all high spins and all multiplicities, independently of the cutoff A. -/
theorem all_spin_tail {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5)
    (i:Fin A) (hi:1 ≤ i.val) (q:ℕ) (hq:0<q) :
    tail l i q ≤ (4*l)*Real.exp (-Fugacity.gap l*(cas (i.val+1):ℝ)*(q:ℝ)) := by
  apply (floor_tail hA hl i hi q hq).trans
  apply log_floor
  · have h := Fugacity.third_le_of_switch hl hs.le; linarith
  · positivity
  · have h := (Fugacity.positive_uniform_gap hl hs).2 (i.val+1) (by omega)
    have h1 : Fugacity.gain l 1 = Real.log (4*l)/3 := by norm_num [Fugacity.gain,mul_comm]
    rw [h1] at h
    have he : 0<(cas (i.val+1):ℝ) := by unfold cas; positivity
    have heq : (cas (i.val+1):ℝ)=((i.val:ℝ)+2)^2-1 := by simp [cas];ring
    have hx : Fugacity.gain l (i.val+1) = Real.log (l*((i.val:ℝ)+2)^2)/(cas (i.val+1):ℝ) := by
      simp [Fugacity.gain,heq];ring_nf
    rw [hx,div_le_iff₀ he] at h
    exact h

#print axioms compare_packets
#print axioms floor_tail
#print axioms all_spin_tail
end LQG.Continuum.Transfer

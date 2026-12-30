import LQG.Phenomenology.GowdyOriginalTriadTailRepair
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open scoped Topology
open Filter
set_option maxHeartbeats 350000
namespace LQG.Phenomenology.GowdyOriginalTriadTailRepair
/-- The actual logarithmic shift losses in the first/second interaction
commutators are strictly smaller at infinity than the x^-1/3 Fock graph
weight; no asymptotic bound on B is an input to this theorem. -/
theorem log_weight_decay (j : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun z : ℝ => (1+Real.log z)^j*z^(-r)) atTop (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ => Real.log z ^ j / z^r) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (j:ℝ) hr).tendsto_div_nhds_zero
  have hb : Tendsto (fun z : ℝ => (2:ℝ)^j*(Real.log z ^ j/z^r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2:ℝ)^j)).mul ht
  apply squeeze_zero' _ _ hb
  · filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with z hz hl
    exact mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hz.le _)
  · filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with z hz hl
    calc
      (1+Real.log z)^j*z^(-r) ≤ (2*Real.log z)^j*z^(-r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (Real.rpow_nonneg hz.le _)
      _ = (2:ℝ)^j*(Real.log z^j/z^r) := by
        rw [mul_pow,Real.rpow_neg hz.le,div_eq_mul_inv]
        ring

theorem actual_B_log_tail (κ ε : ℝ) (j : ℕ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 2) :
    Tendsto (fun n : ℕ => (1+Real.log (x n))^j*B κ ε n*(x n)^(1/3:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := actual_B_decay κ ε hκ hε hε'
  have hxT : Tendsto x atTop atTop := by
    unfold x
    exact tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL : Tendsto (fun n : ℕ => (1+Real.log (x n))^j*(x n)^(-1/3:ℝ)) atTop (𝓝 0) := by
    have h := log_weight_decay j (1/3) (by norm_num)
    have hc := h.comp hxT
    refine hc.congr ?_
    intro n
    change (1+Real.log (x n))^j*(x n)^(-(1/3):ℝ) = (1+Real.log (x n))^j*(x n)^(-1/3:ℝ)
    rw [show (-(1/3):ℝ) = -1/3 by ring]
  have ht : Tendsto (fun n : ℕ => C*((1+Real.log (x n))^j*(x n)^(-1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hL
  apply squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · have hx0 := zero_lt_one.trans_le (x_one_le n)
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [Real.log_nonneg (x_one_le n)]) _) (hB n).1)
      (Real.rpow_nonneg hx0.le _)
  · have hx0 := zero_lt_one.trans_le (x_one_le n)
    have hlog : 0 ≤ (1+Real.log (x n))^j := pow_nonneg (by linarith [Real.log_nonneg (x_one_le n)]) _
    calc
      (1+Real.log (x n))^j*B κ ε n*(x n)^(1/3:ℝ) ≤
        (1+Real.log (x n))^j*(C*(x n)^(-2/3:ℝ))*(x n)^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n).2 hlog)
          (Real.rpow_nonneg hx0.le _)
      _ = C*((1+Real.log (x n))^j*((x n)^(-2/3:ℝ)*(x n)^(1/3:ℝ))) := by ring
      _ = C*((1+Real.log (x n))^j*(x n)^(-1/3:ℝ)) := by
        have hp : (x n)^(-2/3:ℝ)*(x n)^(1/3:ℝ) = (x n)^(-1/3:ℝ) := by
          rw [← Real.rpow_add hx0]
          congr 1 <;> ring
        rw [hp]

#print axioms actual_B_log_tail
end LQG.Phenomenology.GowdyOriginalTriadTailRepair

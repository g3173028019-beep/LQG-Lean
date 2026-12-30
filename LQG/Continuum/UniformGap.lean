import LQG.Continuum.Fugacity
import Mathlib.Analysis.Complex.ExponentialBounds
/-! The strict spin-half window has a uniform gain gap to *all* higher spins,
not just a pointwise strict maximizer. The runner-up is spin 1. -/
noncomputable section
namespace LQG.Continuum.Fugacity
open Real

theorem strict_switch {l : ℝ} (hl : 0<l) :
    gain l 2 < gain l 1 ↔ (9:ℝ)^3 < (4:ℝ)^8*l^5 := by
  have h1 : gain l 1 = (log l + log 4)/3 := by
    norm_num [gain, log_mul hl.ne' (by norm_num : (4:ℝ)≠0)]
  have h2 : gain l 2 = (log l + log 9)/8 := by
    norm_num [gain, log_mul hl.ne' (by norm_num : (9:ℝ)≠0)]
  rw [h1,h2, ← log_lt_log_iff (x:=(9:ℝ)^3) (y:=(4:ℝ)^8*l^5) (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  norm_num
  constructor <;> intro h <;> linarith

theorem third_le_of_switch {l:ℝ} (hl:0<l) (h:(9:ℝ)^3 ≤ (4:ℝ)^8*l^5) : 1/3≤l := by
  by_contra! hlt
  have h' := pow_le_pow_left₀ hl.le hlt.le 5
  norm_num at h h'
  linarith

/-- For λ≥1/3 the logarithmic secant from 9 is no greater than
log(9λ)/8. The conclusion is valid over the whole untruncated spin tower. -/
theorem runnerup_above_two {l:ℝ} (hl:1/3≤l) (k:ℕ) (hk:2≤k) :
    gain l k ≤ gain l 2 := by
  have hlp : 0<l := by linarith
  let x := ((k:ℝ)+1)^2
  have h9 : 9≤x := by
    have hkr : (2:ℝ)≤k := by exact_mod_cast hk
    dsimp [x]
    nlinarith [sq_nonneg ((k:ℝ)-2)]
  have hx : 0<x := by linarith
  have hL : 1 ≤ log (l*9) := (le_log_iff_exp_le (by positivity)).2
    (exp_one_lt_three.le.trans (by linarith))
  have hT := log_le_sub_one_of_pos (x:=x/9) (by positivity)
  rw [log_div hx.ne' (by norm_num : (9:ℝ)≠0)] at hT
  have hB := mul_le_mul_of_nonneg_right hL (show 0≤x-9 by linarith)
  rw [log_mul hlp.ne' (by norm_num : (9:ℝ)≠0)] at hB
  have h2 : gain l 2=(log l + log 9)/8 := by
    norm_num [gain,log_mul hlp.ne' (by norm_num : (9:ℝ)≠0)]
  change log (l*x)/(x-1)≤gain l 2
  rw [h2,log_mul hlp.ne' hx.ne',div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

def gap (l:ℝ) : ℝ := gain l 1 - gain l 2
theorem positive_uniform_gap {l:ℝ} (hl:0<l) (hs : (9:ℝ)^3<(4:ℝ)^8*l^5) :
    0<gap l ∧ ∀ k:ℕ, 2≤k → gain l k≤gain l 1-gap l := by
  constructor
  · exact sub_pos.mpr ((strict_switch hl).2 hs)
  · intro k hk
    simpa [gap] using runnerup_above_two (third_le_of_switch hl hs.le) k hk

#print axioms positive_uniform_gap
end LQG.Continuum.Fugacity

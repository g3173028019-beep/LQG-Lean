import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Han 2602.18665v1 Eq.(7), and 2612.40411v1 §III after Eq.(4).
For the quadratic Casimir cut-off the largest gain-per-Casimir is attained
at spin 1/2 precisely when it beats spin 1. This ranges over all spins. -/
noncomputable section
open Real Set
namespace LQG.Continuum.Fugacity

def gain (l : ℝ) (k : ℕ) : ℝ :=
  Real.log (l * ((k:ℝ)+1)^2) / (((k:ℝ)+1)^2 - 1)

private theorem log_secant {x : ℝ} (hx : 9 ≤ x) :
    (Real.log x - Real.log 4)/(x-4) ≤ (Real.log 9 - Real.log 4)/5 := by
  have h := strictConcaveOn_log_Ioi.concaveOn.antitoneOn_slope_gt
    (show (4:ℝ) ∈ Ioi 0 by norm_num)
  have h' := h (a := 9) (b := x) (by norm_num) (by
    exact ⟨show 0 < x by linarith, by linarith⟩) hx
  norm_num [slope_def_field] at h' ⊢
  exact h'

/-- How the same inequality that beats spin 1 automatically beats all bigger spins. -/
theorem dominant_if_runnerup {l : ℝ} (hl : 0 < l)
    (h12 : gain l 2 ≤ gain l 1) (k : ℕ) (hk : 1 ≤ k) :
    gain l k ≤ gain l 1 := by
  by_cases hone : k = 1
  · simp [hone]
  have hk2 : 2 ≤ k := by omega
  let x := ((k:ℝ)+1)^2
  have hx : 9 ≤ x := by
    have hkr : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
    dsimp [x]
    nlinarith [sq_nonneg ((k:ℝ)-2)]
  have hxp : 0 < x := by linarith
  have hc := log_secant hx
  have hc' := (div_le_div_iff₀ (show 0 < x-4 by linarith) (show (0:ℝ)<5 by norm_num)).mp hc
  have h1 : gain l 1 = (Real.log l + Real.log 4)/3 := by
    norm_num [gain, Real.log_mul hl.ne' (by norm_num : (4:ℝ) ≠ 0)]
  have h2 : gain l 2 = (Real.log l + Real.log 9)/8 := by
    norm_num [gain, Real.log_mul hl.ne' (by norm_num : (9:ℝ) ≠ 0)]
  rw [h1,h2] at h12
  change Real.log (l*x)/(x-1) ≤ gain l 1
  rw [h1, Real.log_mul hl.ne' hxp.ne', div_le_div_iff₀ (by linarith) (by norm_num)]
  have ht : 3*(Real.log 9 - Real.log 4) ≤ 5*(Real.log l + Real.log 4) := by linarith
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ x-4 by linarith)
  nlinarith

theorem all_spins_iff_runnerup {l : ℝ} (hl : 0 < l) :
    (∀ k : ℕ, 1 ≤ k → gain l k ≤ gain l 1) ↔ gain l 2 ≤ gain l 1 :=
  ⟨(fun h => h 2 (by decide)), fun h => dominant_if_runnerup hl h⟩

/-- Algebraic form of the exact switch, with equality allowing degeneracy. -/
theorem all_spins_iff_fugacity {l : ℝ} (hl : 0 < l) :
    (∀ k : ℕ, 1 ≤ k → gain l k ≤ gain l 1) ↔
      (9:ℝ)^3 ≤ (4:ℝ)^8*l^5 := by
  rw [all_spins_iff_runnerup hl]
  have h1 : gain l 1 = (Real.log l + Real.log 4)/3 := by
    norm_num [gain, Real.log_mul hl.ne' (by norm_num : (4:ℝ) ≠ 0)]
  have h2 : gain l 2 = (Real.log l + Real.log 9)/8 := by
    norm_num [gain, Real.log_mul hl.ne' (by norm_num : (9:ℝ) ≠ 0)]
  rw [h1,h2, ← Real.log_le_log_iff (x := (9:ℝ)^3) (y := (4:ℝ)^8*l^5) (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  constructor <;> intro h <;> linarith
#print axioms all_spins_iff_fugacity
end LQG.Continuum.Fugacity

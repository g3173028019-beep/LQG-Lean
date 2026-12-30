import LQG.Phenomenology.HybridMSOriginalHardyLimitRepair
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual logarithmic source tail summability in the original odd
inverse domain proof. A discrete neighboring log potential comparison
replaces a continuum integral without altering the physical n weight. -/
namespace LQG.Phenomenology.HybridMSOriginalLogTailRepair
open scoped BigOperators
set_option maxHeartbeats 350000

noncomputable def logPotential (n : ℕ) : ℝ := 1/(Real.log (n:ℝ))^2
noncomputable def logSource (n : ℕ) : ℝ := 1/((n:ℝ)*(Real.log (n:ℝ))^3)

lemma log_gap (x : ℝ) (hx : 2≤x) :
    1/(x+1)≤Real.log (x+1)-Real.log x := by
  have hx0 : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
  rw [Real.log_div hx0.ne' hx1.ne',show x/(x+1)-1= -(1/(x+1)) by
    field_simp [hx1.ne'];ring] at h
  linarith

lemma log_growth (x : ℝ) (hx : 2≤x) :
    Real.log (x+1)≤2*Real.log x := by
  have hx0 : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have h := Real.log_le_log hx1 (show x+1≤x*x by nlinarith)
  rw [Real.log_mul hx0.ne' hx0.ne'] at h
  linarith

lemma logSource_nonneg (n : ℕ) (hn : 2≤n) : 0≤logSource n := by
  unfold logSource
  have h : 1<(n:ℝ) := by exact_mod_cast (by omega : 1<n)
  exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_pos h).le _))

/-- Actual original inverse source logarithmic tail: one exact
lattice step is paid by a telescoping log^-2 potential. -/
theorem actual_log_source_step (n : ℕ) (hn : 2≤n) :
    logSource n≤8*(logPotential n-logPotential (n+1)) := by
  let x : ℝ := n
  let y := Real.log x
  let z := Real.log (x+1)
  have hx : 2≤x := by
    change (2:ℝ)≤(n:ℝ)
    exact_mod_cast hn
  have hx0 : 0<x := by linarith
  have hy : 0<y := Real.log_pos (by linarith)
  have hz : 0<z := Real.log_pos (by linarith)
  have hgap : 1/(2*x)≤z-y :=
    (one_div_le_one_div_of_le (by linarith : 0<x+1) (by linarith : x+1≤2*x)).trans (log_gap x hx)
  have hzg : z≤2*y := log_growth x hx
  have hnum : (1/(2*x))*y≤(z-y)*(z+y) := by
    exact mul_le_mul hgap (by linarith) hy.le
      ((by positivity : 0≤1/(2*x)).trans hgap)
  have hden : y^2*z^2≤4*y^4 := by
    have hs := pow_le_pow_left₀ hz.le hzg 2
    calc
      _ ≤ y^2*(2*y)^2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by ring
  unfold logSource logPotential
  rw [Nat.cast_add,Nat.cast_one]
  change 1/(x*y^3)≤8*(1/y^2-1/z^2)
  calc
    _ = 8*((1/(2*x))*y/(4*y^4)) := by field_simp [hx0.ne',hy.ne'] <;> ring
    _ ≤ 8*((z-y)*(z+y)/(y^2*z^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ (z-y)*(z+y)/(4*y^4) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left
          ((by positivity : 0≤(1/(2*x))*y).trans hnum) (by positivity) hden
    _ = _ := by field_simp [hy.ne',hz.ne'] <;> ring

theorem actual_log_source_partial (N M : ℕ) (hN : 2≤N) :
    (∑ k ∈ Finset.range M,logSource (k+N))≤
      8*(logPotential N-logPotential (M+N)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hs := actual_log_source_step (M+N) (by omega)
    rw [show M+N+1=M+1+N by omega] at hs
    linarith

/-- Genuine full infinite source tail estimate, not a finite sum
standing in for the actual physical inverse domain. -/
theorem actual_log_source_summable (N : ℕ) (hN : 2≤N) :
    Summable (fun k : ℕ=>logSource (k+N)) ∧
      (∑' k : ℕ,logSource (k+N))≤8*logPotential N := by
  have hb : ∀ M : ℕ,(∑ k ∈ Finset.range M,logSource (k+N))≤8*logPotential N := by
    intro M
    exact (actual_log_source_partial N M hN).trans (by
      have h : 0≤logPotential (M+N) := by unfold logPotential;positivity
      linarith)
  exact ⟨summable_of_sum_range_le (fun k=>logSource_nonneg _ (by omega)) hb,
    Real.tsum_le_of_sum_range_le (fun k=>logSource_nonneg _ (by omega)) hb⟩

#print axioms actual_log_source_step
#print axioms actual_log_source_partial
#print axioms actual_log_source_summable
end LQG.Phenomenology.HybridMSOriginalLogTailRepair

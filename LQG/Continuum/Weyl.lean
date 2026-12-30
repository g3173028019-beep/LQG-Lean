import LQG.Continuum.Refinement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! The normalised SU(2) Weyl radial measure is (2/pi) sin²(t)dt.
Establish its actual character integral and the finite Peter–Weyl projection,
tying the distributional sector to the class-function Hilbert tests. -/
noncomputable section
open Polynomial MeasureTheory Real intervalIntegral
open scoped Interval BigOperators
namespace LQG.Continuum.Weyl

def char (k : ℕ) (t : ℝ) : ℝ := (Chebyshev.U ℝ k).eval (Real.cos t)
def pair (f g : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in 0..Real.pi, f t * g t * (Real.sin t)^2
def kernel (N : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ((k:ℝ)+1) * char k t
theorem char_continuous (k : ℕ) : Continuous (char k) :=
  (Chebyshev.U ℝ k).continuous.comp Real.continuous_cos
theorem kernel_continuous (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (char_continuous i))

private theorem int_cos_mode (z : ℤ) :
    (∫ t in 0..Real.pi, Real.cos ((z:ℝ)*t)) = if z = 0 then Real.pi else 0 := by
  split_ifs with h
  · simp [h]
  · rw [intervalIntegral.integral_comp_mul_left Real.cos (by exact_mod_cast h : (z:ℝ) ≠ 0)]
    simp [integral_cos, Real.sin_int_mul_pi]

private theorem kernel_density (m n : ℕ) (t : ℝ) :
    char m t * char n t * (Real.sin t)^2 =
    (Real.cos (((m:ℤ)-(n:ℤ):ℤ)*t) - Real.cos (((m:ℤ)+(n:ℤ)+2:ℤ)*t))/2 := by
  calc
    char m t * char n t * (Real.sin t)^2 =
        (char m t * Real.sin t) * (char n t * Real.sin t) := by ring
    _ = _ := by
      simp only [char, Chebyshev.U_real_cos, Int.cast_natCast]
      have h := Real.two_mul_sin_mul_sin (((m:ℝ)+1)*t) (((n:ℝ)+1)*t)
      have hsub : ((m:ℝ)+1)*t-((n:ℝ)+1)*t = (((m:ℤ)-(n:ℤ):ℤ):ℝ)*t := by push_cast; ring
      have hadd : ((m:ℝ)+1)*t+((n:ℝ)+1)*t = (((m:ℤ)+(n:ℤ)+2:ℤ):ℝ)*t := by push_cast; ring
      rw [hsub,hadd] at h
      linarith

theorem char_orthogonal (m n : ℕ) : pair (char m) (char n) = if m = n then 1 else 0 := by
  unfold pair
  rw [intervalIntegral.integral_congr (fun t _ => kernel_density m n t),
    intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · rw [int_cos_mode, int_cos_mode]
    have hpos : (m:ℤ)+(n:ℤ)+2 ≠ 0 := by omega
    by_cases h : m = n
    · subst n
      simp [hpos, Real.pi_ne_zero]
    · have hmn : (m:ℤ)-(n:ℤ) ≠ 0 := by omega
      simp [h,hmn,hpos]
  all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma pair_comm (f g : ℝ → ℝ) : pair f g = pair g f := by
  unfold pair
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem pair_kernel_expand (N : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    pair (kernel N) f = ∑ k ∈ Finset.range N, ((k:ℝ)+1) * pair (char k) f := by
  unfold pair kernel
  have heq (t : ℝ) :
      (∑ k ∈ Finset.range N, ((k:ℝ)+1) * char k t) * f t * (Real.sin t)^2 =
      ∑ k ∈ Finset.range N, ((k:ℝ)+1) * (char k t * f t * (Real.sin t)^2) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [intervalIntegral.integral_congr (fun t _ => heq t), intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (((char_continuous i).mul hf).mul (Real.continuous_sin.pow 2))

theorem kernel_test (N k : ℕ) : pair (kernel N) (char k) = if k<N then (k:ℝ)+1 else 0 := by
  rw [pair_kernel_expand _ _ (char_continuous k)]
  simp [char_orthogonal, mul_ite, Finset.sum_ite_eq', Finset.mem_range]

theorem kernel_norm_square (N : ℕ) :
    pair (kernel N) (kernel N) = ∑ k ∈ Finset.range N, ((k:ℝ)+1)^2 := by
  rw [pair_kernel_expand N _ (kernel_continuous N)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pair_comm, kernel_test, ite_eq_left (Finset.mem_range.mp hk)]
  ring

#print axioms char_orthogonal
#print axioms kernel_test
#print axioms kernel_norm_square
end LQG.Continuum.Weyl

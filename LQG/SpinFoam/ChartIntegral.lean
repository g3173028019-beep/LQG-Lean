import LQG.SpinFoam.ProjectivePropagator
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.FunProp

/-! Absolute convergence of the *actual CP¹ propagator* at arbitrary fixed Lorentz
frames, labels and real γ. The chart [1:u] has Ω=d²u; its omitted point is null.
This does not integrate the remaining noncompact SL(2,C) vertex variables. -/
namespace LQG.SpinFoam
open Complex MeasureTheory
noncomputable section

def chart (u : ℂ) : Spinor := (1,u)
theorem chart_ne (u : ℂ) : chart u ≠ (0,0) := by simp [chart]
theorem chart_size (u : ℂ) : sizeSq (chart u) = 1 + ‖u‖ ^ 2 := by
  simp [chart,sizeSq,normSq_eq_norm_sq]

def distortion (X : Frame) : ℝ :=
  sizeSq (transport X (1,0)) + sizeSq (transport X (0,1))

/-- A fixed-frame inverse norm bound from the preserved determinant: no
compactness assumption on X and no identification of the two frames. -/
theorem transport_coercive (X : Frame) (z : Spinor) :
    sizeSq z ≤ sizeSq (transport X z) * distortion X := by
  have one := lagrange (transport X z) (transport X (1,0))
  have two := lagrange (transport X z) (transport X (0,1))
  rw [transport_determinant] at one two
  simp [areaDet] at one two
  unfold sizeSq distortion
  change normSq z.1 + normSq z.2 ≤ sizeSq (transport X z) *
    (sizeSq (transport X (1,0)) + sizeSq (transport X (0,1)))
  rw [mul_add]
  linarith [normSq_nonneg (herm (transport X z) (transport X (1,0))),
    normSq_nonneg (herm (transport X z) (transport X (0,1)))]

def chartDensity (γ : ℝ) (n : ℕ) (X Y : Frame) (xi eta : Spinor) (u : ℂ) : ℂ :=
  eprlIntegrand γ n X Y (chart u) xi eta /
    ((sizeSq (transport X (chart u)) * sizeSq (transport Y (chart u)) : ℝ) : ℂ)

theorem chartDensity_bound (γ : ℝ) (n : ℕ) (X Y : Frame) {xi eta : Spinor}
    (hx : sizeSq xi = 1) (hy : sizeSq eta = 1) (u : ℂ) :
    ‖chartDensity γ n X Y xi eta u‖ ≤
      (distortion X * distortion Y) * ((1 + ‖u‖^2)^2)⁻¹ := by
  let A := sizeSq (transport X (chart u))
  let B := sizeSq (transport Y (chart u))
  have hpA : 0 < A := sizeSq_pos (transport_ne_zero _ (chart_ne _))
  have hpB : 0 < B := sizeSq_pos (transport_ne_zero _ (chart_ne _))
  have hK : ‖eprlIntegrand γ n X Y (chart u) xi eta‖ ≤ 1 := by
    apply (sq_le_one_iff₀ (norm_nonneg _)).mp
    rw [← normSq_eq_norm_sq, eprlIntegrand_normSq]
    exact pow_le_one₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..))
      (wedgeRatio_le_one (transport_ne_zero _ (chart_ne _))
        (transport_ne_zero _ (chart_ne _)) hx hy)
  have hX := transport_coercive X (chart u)
  have hY := transport_coercive Y (chart u)
  rw [chart_size] at hX hY
  have hnorm : 0 ≤ 1 + ‖u‖ ^ 2 := by positivity
  have H : (1+‖u‖^2)^2 ≤ (distortion X * distortion Y) * (A*B) := by
    calc
      _ = (1+‖u‖^2) * (1+‖u‖^2) := sq _
      _ ≤ (A * distortion X) * (B * distortion Y) :=
        mul_le_mul hX hY hnorm (hnorm.trans hX)
      _ = _ := by ring
  unfold chartDensity
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hpA hpB),← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hK (mul_pos hpA hpB).le).trans
    ((div_le_div_iff₀ (mul_pos hpA hpB) (by positivity)).mpr (by simpa using H))

theorem chartDensity_measurable (γ : ℝ) (n : ℕ) (X Y : Frame) (xi eta : Spinor) :
    Measurable (chartDensity γ n X Y xi eta) := by
  unfold chartDensity eprlIntegrand coherentKernel angular transport chart sizeSq herm
  fun_prop

theorem propagator_absolutely_integrable (γ : ℝ) (n : ℕ) (X Y : Frame) {xi eta : Spinor}
    (hx : sizeSq xi = 1) (hy : sizeSq eta = 1) :
    Integrable (chartDensity γ n X Y xi eta) := by
  have major : Integrable (fun u : ℂ => ((1 + ‖u‖^2)^2)⁻¹) := by
    have h : Integrable (fun u : ℂ => (1 + ‖u‖^2) ^ (-(4:ℝ)/2)) :=
      integrable_rpow_neg_one_add_norm_sq (by norm_num)
    convert h using 1
    ext u
    rw [show -(4:ℝ)/2 = -(2:ℝ) by norm_num, Real.rpow_neg (by positivity)]
    norm_num
  exact (major.const_mul (distortion X * distortion Y)).mono'
    (chartDensity_measurable γ n X Y xi eta).aestronglyMeasurable
    (Filter.Eventually.of_forall (chartDensity_bound γ n X Y hx hy))

#print axioms transport_coercive
#print axioms chartDensity_bound
#print axioms propagator_absolutely_integrable
end
end LQG.SpinFoam

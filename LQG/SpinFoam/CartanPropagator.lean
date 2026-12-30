import LQG.SpinFoam.BoostMeasure
import LQG.SpinFoam.CoherentVertex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Relative-frame Cartan boost. In these actual SL(2,C) frames the integral of
the positive projective measure is exactly πr/sinh r, continuously π at zero.
This bounds arbitrary-spin kernels independently of magnetic polarization. -/
namespace LQG.SpinFoam
open MeasureTheory Complex Matrix Filter
open scoped Topology ComplexConjugate
noncomputable section

def cartanFrame (r : ℝ) : Frame :=
  ⟨!![((Real.exp (r/2) : ℝ):ℂ), 0; 0, ((Real.exp (-(r/2)) : ℝ):ℂ)], by
    rw [Matrix.det_fin_two_of,zero_mul,sub_zero,← ofReal_mul,← Real.exp_add]
    simp⟩

theorem unitChartSize (u : ℂ) :
    sizeSq (transport (1 : Frame) (chart u)) = 1 + ‖u‖^2 := by
  simp [transport,chart,sizeSq,Matrix.SpecialLinearGroup.coe_one,normSq_eq_norm_sq]

theorem cartanChartSize (r : ℝ) (u : ℂ) :
    sizeSq (transport (cartanFrame r) (chart u)) =
      Real.exp r + Real.exp (-r) * ‖u‖^2 := by
  have h₁ : Real.exp (r/2) * Real.exp (r/2) = Real.exp r := by rw [← Real.exp_add]; ring_nf
  have h₂ : Real.exp (-(r/2)) * Real.exp (-(r/2)) = Real.exp (-r) := by
    rw [← Real.exp_add]; ring_nf
  simp [-Complex.ofReal_exp,transport,cartanFrame,chart,sizeSq,normSq_mul, normSq_ofReal,h₁,h₂,
    ← normSq_eq_norm_sq]

def bareChartMass (r : ℝ) (u : ℂ) : ℝ :=
  (sizeSq (transport 1 (chart u)) * sizeSq (transport (cartanFrame r) (chart u)))⁻¹

theorem cartan_mass_nonzero {r : ℝ} (hr : r ≠ 0) :
    (∫ u : ℂ, bareChartMass r u) = Real.pi * (r/Real.sinh r) := by
  have hab : Real.exp r ≠ Real.exp (-r) := by
    intro he
    have hh := Real.exp_injective he
    apply hr
    linarith
  simp only [bareChartMass,unitChartSize,cartanChartSize]
  rw [complex_normSq_radial (fun t => ((1+t) * (Real.exp r + Real.exp (-r)*t))⁻¹),
    radial_Mobius_integral _ _ (Real.exp_pos _) (Real.exp_pos _) hab,Real.log_div
    (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp, Real.sinh_eq, div_div_eq_mul_div]
  ring

theorem cartan_mass_zero : (∫ u : ℂ, bareChartMass 0 u) = Real.pi := by
  simp only [bareChartMass,unitChartSize,cartanChartSize,neg_zero,Real.exp_zero,one_mul,← sq]
  rw [complex_normSq_radial (fun t : ℝ => ((1+t)^2)⁻¹),radial_identity_integral,mul_one]

theorem bareChart_integrable (r : ℝ) : Integrable (bareChartMass r) := by
  have hid (u : ℂ) : bareChartMass r u =
      ‖chartDensity 0 0 1 (cartanFrame r) (1,0) (0,1) u‖ := by
    simp [chartDensity,eprlIntegrand,coherentKernel,bareChartMass,norm_real,
      abs_of_nonneg (sizeSq_nonneg _)]
  have HI := (propagator_absolutely_integrable 0 0 1 (cartanFrame r)
    (xi := (1,0)) (eta := (0,1)) (by simp [sizeSq]) (by simp [sizeSq])).norm
  simpa only [funext hid] using HI

theorem cartan_edge_envelope (γ : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) {xi eta : Spinor}
    (hx : sizeSq xi = 1) (hy : sizeSq eta = 1) :
    ‖∫ u : ℂ, chartDensity γ n 1 (cartanFrame r) xi eta u‖ ≤ Real.pi * (r/Real.sinh r) := by
  rw [← cartan_mass_nonzero hr]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((propagator_absolutely_integrable γ n 1 (cartanFrame r) hx hy).norm)
      (bareChart_integrable _) (fun u => ?_))
  have hK : ‖eprlIntegrand γ n 1 (cartanFrame r) (chart u) xi eta‖ ≤ 1 := by
    apply (sq_le_one_iff₀ (norm_nonneg _)).mp
    rw [← normSq_eq_norm_sq,eprlIntegrand_normSq]
    exact pow_le_one₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..))
      (wedgeRatio_le_one (transport_ne_zero _ (chart_ne _))
        (transport_ne_zero _ (chart_ne _)) hx hy)
  unfold chartDensity bareChartMass
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _)),← one_div]
  exact div_le_div_of_nonneg_right hK (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _))

#print axioms cartanChartSize
#print axioms cartan_mass_nonzero
#print axioms cartan_mass_zero
#print axioms cartan_edge_envelope
end
end LQG.SpinFoam

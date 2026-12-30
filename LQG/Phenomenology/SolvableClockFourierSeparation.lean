import LQG.Phenomenology.SolvableClockCosineProbe
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! # Fourier separation in the exact scalar-clock spectral test
Every L¹ function whose entire ordinary Fourier transform vanishes is zero
almost everywhere. The Schwartz inversion used here only acts on smooth test
functions, so no continuity of an unknown physical state is presumed. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open Real Complex Filter Set MeasureTheory SchwartzMap FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff
noncomputable section

private theorem dual_test {f:ℝ→ℂ}(hf:Integrable f)(g:𝓢(ℝ,ℂ)):
    (∫x:ℝ,𝓕 g x*f x)=∫u:ℝ,g u*(𝓕 f u):=by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L:=innerₗ ℝ) continuous_fourierChar continuous_inner g.integrable hf

theorem ordinary_fourier_separates {f:ℝ→ℂ}(hf:Integrable f)(Hz:∀u,𝓕 f u=0):∀ᵐx,f x=0:=by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro q hq hc
  have Hc:HasCompactSupport (Complex.ofRealCLM ∘ q):=hc.comp_left rfl
  have Hd:ContDiff ℝ ∞ (Complex.ofRealCLM ∘ q):=by fun_prop
  let g:𝓢(ℝ,ℂ):=Hc.toSchwartzMap Hd
  have H:=dual_test hf (𝓕⁻ g)
  simp only [fourier_fourierInv_eq,Hz,mul_zero,integral_zero] at H
  simpa [g,Complex.real_smul] using H

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.ordinary_fourier_separates

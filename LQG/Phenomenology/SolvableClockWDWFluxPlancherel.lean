import LQG.Phenomenology.SolvableClockWDWSharpDetector
import Mathlib.Analysis.Fourier.LpSpace

/-! # No missing wave-packet probability in the one-sided Fourier channel
The actual half-axis integral is an ordinary continuous Fourier readout,
not an abstract L² class. Identify its representative using Schwartz tests
before applying Plancherel and the 2π angular-frequency Jacobian. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.SolvableProb Complex Filter Set MeasureTheory SchwartzMap FourierTransform
open scoped FourierTransform SchwartzMap InnerProductSpace ContDiff
noncomputable section

theorem pointwise_to_L2 {f:ℝ→ℂ}(h:Integrable f)(p:MemLp f 2):
    (𝓕 (p.toLp f) : Lp ℂ 2 (volume:Measure ℝ)) =ᵐ[volume] (𝓕 f):=by
  have C:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) C.locallyIntegrable
  intro q hq hc
  have Hc:HasCompactSupport (Complex.ofRealCLM ∘ q):=hc.comp_left rfl
  have Hd:ContDiff ℝ ∞ (Complex.ofRealCLM ∘ q):=by fun_prop
  let g:𝓢(ℝ,ℂ):=Hc.toSchwartzMap Hd
  have D:=congrArg (fun T:𝓢'(ℝ,ℂ)=>T g) (Lp.fourier_toTemperedDistribution_eq (p.toLp f))
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] at D
  have E:(∫x:ℝ,𝓕 g x*(p.toLp f) x)=(∫x:ℝ,𝓕 g x*f x):=by
    apply integral_congr_ae;filter_upwards [p.coeFn_toLp] with x hx;rw [hx]
  have B:(∫x:ℝ,𝓕 g x*f x)=∫u:ℝ,g u*(𝓕 f u):=by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
      (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner g.integrable h
  simpa [g,Complex.real_smul] using D.symm.trans (E.trans B)

theorem hilbert_mass {α:Type*}[MeasurableSpace α]{μ:Measure α}(v:Lp ℂ 2 μ):
    (∫x,‖v x‖^2 ∂μ)=‖v‖^2:=by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  calc _=inner ℂ v v:=by rw [L2.inner_def];apply integral_congr_ae;exact Eventually.of_forall fun x=>by simp only [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow] <;> rfl
       _=_:=by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl

theorem ordinary_mass {f:ℝ→ℂ}(h:Integrable f)(p:MemLp f 2):
    (∫u:ℝ,‖𝓕 f u‖^2)=∫x:ℝ,‖f x‖^2:=by
  calc _=∫u:ℝ,‖(𝓕 (p.toLp f) : Lp ℂ 2 (volume:Measure ℝ)) u‖^2:=by
         apply integral_congr_ae;filter_upwards [pointwise_to_L2 h p] with x hx;rw [hx]
       _=‖p.toLp f‖^2:=by rw [hilbert_mass,Lp.norm_fourier_eq]
       _=_:=by rw [←hilbert_mass];apply integral_congr_ae;filter_upwards [p.coeFn_toLp] with x hx;rw [hx]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.ordinary_mass

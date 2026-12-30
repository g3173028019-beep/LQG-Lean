import LQG.Phenomenology.SolvableClockFourierSeparation

/-! # The actual positive-axis spectral weight as a two-sided integrable test
The folded density is extended by zero first, then reflected. Its Fourier
transform is twice the physical cosine matrix element, including the 2π
convention in the ordinary Lebesgue Fourier transform. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter Set MeasureTheory
open scoped Topology FourierTransform ENNReal
noncomputable section

def axisLift (g:Spe):ℝ→ℂ:=(Ioi 0).indicator (fun x:ℝ=>(firstWeight x:ℂ)*g x)
def mirror (g:Spe)(x:ℝ):ℂ:=axisLift g x+axisLift g (-x)
def fourPhase(a x:ℝ):ℂ:=Complex.exp (((a*x:ℝ):ℂ)*I)

theorem lift_integrable(g:Spe):Integrable (axisLift g):=by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have H:=finite_g g
  have wm:Measurable (fun k=>ENNReal.ofReal (firstWeight k)):=by unfold firstWeight;fun_prop
  have W:=(integrable_withDensity_iff_integrable_smul' (μ:=volume.restrict (Ioi (0:ℝ))) wm (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp H
  apply W.congr;filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [ENNReal.toReal_ofReal (weight_pos hk).le,Complex.real_smul]

theorem phase_norm(a x:ℝ):‖fourPhase a x‖=1:=by simp [fourPhase,Complex.norm_exp_mul_I]

theorem phase_l1 {f:ℝ→ℂ}(hf:Integrable f)(a:ℝ):Integrable (fun x=>fourPhase a x*f x):=by
  apply hf.norm.mono' (((show Continuous (fourPhase a) by unfold fourPhase;fun_prop).aestronglyMeasurable).mul hf.aestronglyMeasurable)
  apply Eventually.of_forall;intro x;change ‖fourPhase a x*f x‖≤‖f x‖;rw [norm_mul,phase_norm,one_mul]

theorem phase_pair(a x:ℝ):fourPhase a x+fourPhase a (-x)=2*(Real.cos (a*x):ℂ):=by
  simp only [fourPhase,mul_neg,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring

theorem mirror_int(g:Spe):Integrable (mirror g):=(lift_integrable g).add (lift_integrable g).comp_neg

theorem mirror_fourier(g:Spe)(u:ℝ):𝓕 (mirror g) u=2*(∫k,cosTest g (-2*π*u) k ∂physicalMeasure):=by
  let a:ℝ:= -2*π*u
  have R:Integrable (fun x=>fourPhase a (-x)*axisLift g x):=by
    apply (phase_l1 (lift_integrable g) (-a)).congr
    apply Eventually.of_forall;intro x;change fourPhase (-a) x*axisLift g x=fourPhase a (-x)*axisLift g x;unfold fourPhase;rw [neg_mul,mul_neg]
  have refl:(∫x,fourPhase a x*axisLift g (-x))=∫x,fourPhase a (-x)*axisLift g x:=by
    simpa only [neg_neg] using integral_neg_eq_self (fun x=>fourPhase a (-x)*axisLift g x) volume
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc _=∫x:ℝ,fourPhase a x*axisLift g x+fourPhase a x*axisLift g (-x):=by
            apply integral_congr_ae;apply Eventually.of_forall;intro x
            simp only [smul_eq_mul,mirror,fourPhase,a];rw [show -2*π*x*u= -2*π*u*x by ring,mul_add]
       _=(∫x,fourPhase a x*axisLift g x)+(∫x,fourPhase a x*axisLift g (-x)):=integral_add (phase_l1 (lift_integrable g) a) (phase_l1 (lift_integrable g).comp_neg a)
       _=∫x:ℝ,(fourPhase a x+fourPhase a (-x))*axisLift g x:=by
            rw [refl,←integral_add (phase_l1 (lift_integrable g) a) R];simp only [add_mul]
       _=2*(∫x in Ioi (0:ℝ),(firstWeight x:ℂ)*cosTest g a x):=by
            rw [←integral_const_mul,←integral_indicator measurableSet_Ioi];apply integral_congr_ae;apply Eventually.of_forall;intro x
            by_cases hp:x∈Ioi (0:ℝ)
            · simp [hp,phase_pair,axisLift,cosTest];ring
            · simp [hp,axisLift]
       _=_:=by rw [weighted_integral]

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.mirror_fourier

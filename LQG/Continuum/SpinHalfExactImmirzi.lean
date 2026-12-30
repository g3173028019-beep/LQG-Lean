import LQG.Continuum.SpinHalfOscillatoryPrimitive
import LQG.Continuum.SpinHalfRadialTrace
/-! Entire first physical spin trace at arbitrary real Immirzi parameter
and finite nonzero rapidity, retaining both magnetic weights. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.Magnetic BoostJet
def halfTrace (g R:ℝ):ℂ:=(transfer g R 1 0+transfer g R 1 1)/2
theorem half_integrand (ρ r:ℝ){t:ℝ}(ht:0  ≤  t)(k:ℕ):
    magIntegrand ρ r 1 k t= (positiveKernel r 1 k t:ℂ)*osc ρ (rapidPhase r t):=by
  have h: ρ*((1:ℝ)/2)*Real.log (length r t/length (-r) t)=ρ*rapidPhase r t:=by
    rw [Real.log_div (rlen_pos r ht).ne' (rlen_pos (-r) ht).ne'];unfold rapidPhase;ring
  unfold magIntegrand weight positiveKernel osc;norm_num;push_cast at h ⊢
  have hc:=congrArg Complex.ofReal h
  push_cast at hc
  rw [hc]
  ring
theorem half_int_phase (ρ r:ℝ){k:ℕ}(hk:k ≤ 1):IntegrableOn (magIntegrand ρ r 1 k) (Ioi 0):=by
  apply (half_int r hk).norm.mono'
  · apply Measurable.aestronglyMeasurable;unfold magIntegrand weight length productSize;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [half_integrand ρ r ht.le,norm_mul,show ‖osc ρ (rapidPhase r t)‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one,Complex.norm_real]
theorem trace_integral (g R:ℝ):halfTrace g R=∫t in Ioi (0:ℝ),oscDensity (rhoHan g 1) (R/2) t:=by
  let ρ:=rhoHan g 1;let r:=R/2
  change (magneticTransfer (ρ/(1:ℝ)) r 1 0+magneticTransfer (ρ/1) r 1 1)/2=_
  rw [div_one];unfold magneticTransfer
  have e:=integral_add (half_int_phase ρ r (k:=0) (by decide)) (half_int_phase ρ r (k:=1) (by decide))
  have e':(∫t in Ioi (0:ℝ),magIntegrand ρ r 1 0 t+magIntegrand ρ r 1 1 t)=∫t in Ioi (0:ℝ),oscDensity ρ r t:=by
    apply integral_congr_ae;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [half_integrand ρ r ht.le,half_integrand ρ r ht.le,oscDensity,←add_mul]
    congr 1;unfold positiveKernel rad;push_cast;norm_num;ring
  rw [e] at e';change _=∫t in Ioi (0:ℝ),oscDensity ρ r t;rw [←e'];push_cast;ring
theorem endpoint_diff (ρ r:ℝ):endpoint ρ r-endpoint ρ (-r)=
  (((2*(Real.sinh r*Real.cos (ρ*r)+ρ*Real.cosh r*Real.sin (ρ*r))/(1+ρ^2):ℝ)):ℂ):=by
  unfold endpoint osc
  simp only [mul_neg,Real.sinh_neg,Real.cosh_neg,ofReal_neg,ofReal_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  push_cast;rw [←Complex.ofReal_mul ρ r]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin];ring_nf <;> simp [I_sq] <;> ring
theorem full_immirzi (g R:ℝ)(hR:R≠0):
    halfTrace g R=(( (Real.sinh (R/2)*Real.cos (rhoHan g 1*(R/2))+rhoHan g 1*Real.cosh (R/2)*Real.sin (rhoHan g 1*(R/2)))/
      ((1+(rhoHan g 1)^2)*Real.sinh (R/2)*Real.cosh (R/2)^2):ℝ):ℂ):=by
  rw [trace_integral,osc_integral _ _ (div_ne_zero hR (by norm_num)),endpoint_diff,Real.sinh_two_mul]
  rw [←Complex.ofReal_div];apply congrArg Complex.ofReal
  have a:Real.sinh (R/2)≠0:=Real.sinh_ne_zero.mpr (div_ne_zero hR (by norm_num))
  have b:Real.cosh (R/2)≠0:=(Real.cosh_pos _).ne'
  have d:1+(rhoHan g 1)^2≠0:=by positivity
  field_simp [a,b,d] <;> ring
#print axioms full_immirzi
end LQG.Continuum.BoostRadial

import LQG.Continuum.LorentzPhaseVariable
import LQG.Continuum.SpinHalfRadialPrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Exact complex primitive for the full first-spin trace at arbitrary
principal-series phase. The two magnetic modes are traced before using
the symmetric chart, so the result is not the value of a selected mode. -/
noncomputable section
open Real Set MeasureTheory Filter Complex
open scoped Topology
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.Magnetic
def osc (ρ s:ℝ):ℂ:=Complex.exp ((ρ*s:ℝ)*I)
def endpoint (ρ s:ℝ):ℂ:=((Real.sinh s:ℂ)-I*(ρ:ℂ)*(Real.cosh s:ℂ))*osc ρ s/((1+ρ^2:ℝ):ℂ)
theorem osc_d (ρ s:ℝ):HasDerivAt (osc ρ) ((ρ:ℂ)*I*osc ρ s) s:=by
  have d:HasDerivAt (fun x:ℝ=>ρ*x) ρ s:=by simpa using! (hasDerivAt_id s).const_mul ρ
  unfold osc;apply (d.ofReal_comp.mul_const I).cexp.congr_deriv;simp only [ofReal_mul];ring
theorem endpoint_d (ρ s:ℝ):HasDerivAt (endpoint ρ) ((Real.cosh s:ℂ)*osc ρ s) s:=by
  have h:=(((Real.hasDerivAt_sinh s).ofReal_comp.sub ((Real.hasDerivAt_cosh s).ofReal_comp.const_mul (I*(ρ:ℂ)))).mul (osc_d ρ s)).div_const ((1+ρ^2:ℝ):ℂ)
  apply h.congr_deriv
  have n:((1+ρ^2:ℝ):ℂ)≠0:=by exact_mod_cast (show (1+ρ^2:ℝ)≠0 by positivity)
  change (((Real.cosh s:ℂ)-I*(ρ:ℂ)*(Real.sinh s:ℂ))*osc ρ s+((Real.sinh s:ℂ)-I*(ρ:ℂ)*(Real.cosh s:ℂ))*((ρ:ℂ)*I*osc ρ s))/((1+ρ^2:ℝ):ℂ)=(Real.cosh s:ℂ)*osc ρ s
  apply (div_eq_iff n).mpr;simp only [ofReal_add,ofReal_one,ofReal_pow]
  linear_combination -(osc ρ s)*(Real.cosh s:ℂ)*(ρ:ℂ)^2*Complex.I_sq
def oscDensity (ρ r t:ℝ):ℂ:=(rad (separation r) t:ℂ)*osc ρ (rapidPhase r t)
theorem osc_integrable (ρ r:ℝ):IntegrableOn (oscDensity ρ r) (Ioi 0):=by
  apply (full_radial (sep_nonneg r)).1.norm.mono'
  · apply Measurable.aestronglyMeasurable;unfold oscDensity rad productSize osc rapidPhase length;fun_prop
  · exact Eventually.of_forall (fun t=>by rw [oscDensity,norm_mul,show ‖osc ρ (rapidPhase r t)‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one,Complex.norm_real])
theorem phase_primitive (ρ r t:ℝ)(ht:0 ≤ t):
    HasDerivAt (fun x:ℝ=>endpoint ρ (rapidPhase r x))
      (((-Real.sinh (2*r)*Real.cosh r:ℝ):ℂ)*oscDensity ρ r t) t:=by
  have d:=(endpoint_d ρ (rapidPhase r t)).scomp t (phase_d r ht)
  apply d.congr_deriv
  simp only [Complex.real_smul,phase_cosh r ht,oscDensity,rad];push_cast;ring
theorem osc_integral (ρ r:ℝ)(hr:r≠0): (∫t in Ioi (0:ℝ),oscDensity ρ r t)=
      (endpoint ρ r-endpoint ρ (-r))/((Real.sinh (2*r)*Real.cosh r:ℝ):ℂ):=by
  let c:ℂ:=((-Real.sinh (2*r)*Real.cosh r:ℝ):ℂ)
  have cn:((Real.sinh (2*r)*Real.cosh r:ℝ):ℂ)≠0:=by exact_mod_cast mul_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero (by norm_num) hr)) (Real.cosh_pos r).ne'
  have h:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht=>phase_primitive ρ r t ht)
    ((osc_integrable ρ r).const_mul c) ((endpoint_d ρ (-r)).continuousAt.tendsto.comp (phase_inf r))
  rw [integral_const_mul,phase_zero] at h
  apply (eq_div_iff cn).mpr
  change c*(∫t in Ioi (0:ℝ),oscDensity ρ r t)=_ at h
  dsimp [c] at h;push_cast at h ⊢;linear_combination -h
#print axioms osc_integral
end LQG.Continuum.BoostRadial

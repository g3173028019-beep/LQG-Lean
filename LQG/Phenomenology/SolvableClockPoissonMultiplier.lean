import LQG.Phenomenology.SolvableClockLaplace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Absolute-value frequency multiplier for a one-sided quantum clock
A positive, absolutely integrable heat mixture checks the exact scalar
multiplier underlying the nonlocal |∂ₛ| action, including its factor
π/2. No conditionally convergent Dirichlet integral is interchanged. -/
namespace LQG.Phenomenology.ClockReturn.Poisson
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def kernel (k u:ℝ):ℝ:=(1-cos (k*u))/u^2
def mixture (v u:ℝ):ℝ:=v*exp (-v*u)*(1-cos u)

private theorem cs (v u:ℝ):(laplace 0 ((v:ℂ)-Complex.I) u).re=exp (-v*u)*cos u:=by
  simp [laplace,Complex.exp_re,Complex.mul_re,Complex.mul_im]

private theorem base (v u:ℝ):(laplace 0 (v:ℂ) u).re=exp (-v*u):=by
  simp [laplace,Complex.exp_re,Complex.mul_re,Complex.mul_im]

private theorem core (v u:ℝ):mixture v u=v*((laplace 0 (v:ℂ) u).re-(laplace 0 ((v:ℂ)-Complex.I) u).re):=by
  rw [cs,base];unfold mixture;ring

private theorem int_row {v:ℝ}(hv:0<v):IntegrableOn (mixture v) (Ioi 0) ∧
    (∫u in Ioi (0:ℝ),mixture v u)=(1+v^2)⁻¹:=by
  have h1:=laplace_integrable 0 (a:=(v:ℂ)) (by simpa using hv)
  have h2:=laplace_integrable 0 (a:=(v:ℂ)-Complex.I) (by simpa using hv)
  have p:=laplace_moment 0 (a:=(v:ℂ)) (by simpa using hv)
  have q:=laplace_moment 0 (a:=(v:ℂ)-Complex.I) (by simpa using hv)
  have hfun:=funext (core v)
  rw [hfun];refine ⟨(h1.re.sub h2.re).const_mul _,?_⟩
  rw [integral_const_mul];change v*(∫ x in Ioi (0:ℝ),RCLike.re (laplace 0 (v:ℂ) x)-RCLike.re (laplace 0 ((v:ℂ)-Complex.I) x))=_
  rw [integral_sub h1.re h2.re,integral_re h1,integral_re h2,p,q];simp only [RCLike.re_to_complex]
  norm_num [Complex.div_re,Complex.normSq_apply];field_simp [hv.ne',show 1+v^2≠0 by positivity] <;> ring

private theorem int_col {u:ℝ}(hu:0<u):(∫v in Ioi (0:ℝ),mixture v u)=kernel 1 u:=by
  have h:=laplace_integrable 1 (a:=(u:ℂ)) (by simpa using hu)
  have hh:=laplace_moment 1 (a:=(u:ℂ)) (by simpa using hu)
  have H (v:ℝ):mixture v u=(1-cos u)*(laplace 1 (u:ℂ) v).re:=by simp [mixture,laplace,Complex.exp_re,Complex.mul_re];ring_nf
  simp_rw [H];rw [integral_const_mul];change _*(∫v in Ioi (0:ℝ),RCLike.re (laplace 1 (u:ℂ) v))=_
  rw [integral_re h,hh];simp [RCLike.re_to_complex,kernel,div_eq_mul_inv];left;rw [←Complex.ofReal_pow,Complex.ofReal_re];field_simp [hu.ne'] <;> ring

theorem unit_multiplier:(∫u in Ioi (0:ℝ),kernel 1 u)=π/2:=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have H:Integrable (Function.uncurry mixture) (μ.prod μ):=by
    apply (integrable_prod_iff (by unfold Function.uncurry mixture;fun_prop)).mpr;constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;exact (int_row hv).1
    · apply integrable_inv_one_add_sq.integrableOn.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      change (1+v^2)⁻¹=∫u,‖mixture v u‖ ∂μ;rw [←(int_row hv).2];apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg hv.le (exp_pos _).le) (sub_nonneg.mpr (cos_le_one _)))).symm
  calc _=∫u,∫v,mixture v u ∂μ ∂μ:=integral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu;exact (int_col hu).symm)
       _=∫v,∫u,mixture v u ∂μ ∂μ:=(integral_integral_swap H).symm
       _=∫v in Ioi (0:ℝ),(1+v^2)⁻¹:=integral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;exact (int_row hv).2)
       _=_:=by rw [integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]

theorem true_multiplier {k:ℝ}(hk:0<k):(∫u in Ioi (0:ℝ),kernel k u)=k*(π/2):=by
  have H (u:ℝ):kernel k u=k^2*kernel 1 (k*u):=by unfold kernel;rw [one_mul,mul_pow];by_cases hu:u=0 <;> simp_all [div_eq_mul_inv,hk.ne',mul_assoc,mul_left_comm,mul_comm]
  simp_rw [H];rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hk,mul_zero,unit_multiplier,smul_eq_mul];field_simp [hk.ne']

theorem kernel_int {k:ℝ}(hk:0<k):IntegrableOn (kernel k) (Ioi 0):=Integrable.of_integral_ne_zero (by rw [true_multiplier hk];positivity)

end
end LQG.Phenomenology.ClockReturn.Poisson
#print axioms LQG.Phenomenology.ClockReturn.Poisson.true_multiplier

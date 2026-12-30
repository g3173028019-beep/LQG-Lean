import LQG.SpinFoam.GenuineStationaryAction
import LQG.SpinFoam.NonlinearSaddleZoom
import LQG.SpinFoam.ReggeFresnelCoefficient

/-! Nonlinear physical vertex-kernel powers themselves converge in
√m-scaled coordinates, after removal of their true stationary phase.
This pointwise statement is used under an independently proved
Gaussian majorant. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Filter Finset Fresnel
open scoped Topology BigOperators
noncomputable section
variable (S:CriticalConfiguration)
def relative(p:Face→ℝ)(v:LieDomain):ℂ:=∏e,S.K p e v/S.K p e 0
theorem relative_labelled(p:Face→ℝ)(v:LieDomain):S.relative p v*labelledVertex p S.D=∏e,S.K p e v:=by
  rw [relative,labelledVertex];simp_rw [←S.reference_is_labelled p];rw [←prod_mul_distrib]
  exact prod_congr rfl (fun e _=>div_mul_cancel₀ _ (S.reference_nz p e))
theorem relative_one(p:Face→ℝ):S.relative p 0=1:=by simp [relative,S.reference_nz]
theorem action_zero(p:Face→ℝ):S.action p 0=0:=by simp [action,logK,S.reference_nz]
theorem local_exp(p:Face→ℝ):S.relative p=ᶠ[𝓝 0] fun v=>Complex.exp (S.action p v):=by
  have near:=Filter.eventually_all.2 (fun e=>(S.local_smooth p e).continuousAt.eventually_ne (S.reference_nz p e))
  filter_upwards [near] with v hv
  simp only [relative,action,exp_sum,logK,exp_log (div_ne_zero (hv _) (S.reference_nz p _))]
theorem kernel_bounded(p:Face→ℝ)(e:Face)(v:LieDomain):‖S.K p e v‖≤1:=by
  let E:=S.ends e v
  have q:=coherentKernel_normSq (S.D.twoSpin e) (p e) E.1 E.2 (S.D.front e) (S.D.back e)
  change normSq (S.K p e v)=_ at q;rw [normSq_eq_norm_sq] at q
  have R:wedgeRatio E.1 E.2 (S.D.front e) (S.D.back e)≤1:=by
    by_cases a:E.1=(0,0)
    · simp [a,wedgeRatio,projection,sizeSq,herm]
    by_cases b:E.2=(0,0)
    · simp [b,wedgeRatio,projection,sizeSq,herm]
    exact wedgeRatio_le_one a b (S.D.unitFront e) (S.D.unitBack e)
  have z:(wedgeRatio E.1 E.2 (S.D.front e) (S.D.back e))^(S.D.twoSpin e)≤1:=pow_le_one₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..)) R
  nlinarith
theorem relative_bounded(p:Face→ℝ)(v:LieDomain):‖S.relative p v‖≤1:=by
  rw [relative,norm_prod];apply prod_le_one₀
  · intro _ _;exact norm_nonneg _
  intro e _;rw [norm_div,S.reference_unit,div_one];exact S.kernel_bounded p e v
theorem relative_measurable(p:Face→ℝ):Measurable (S.relative p):=by
  apply Finset.measurable_prod;intro e _
  apply Measurable.div_const
  have M:Measurable (fieldK (S.D.twoSpin e) (p e) (S.D.front e) (S.D.back e)):=by unfold fieldK coherentKernel LQG.SpinFoam.angular sizeSq herm antipode;fun_prop
  exact M.comp (S.ends_smooth e).continuous.measurable
theorem pointwise_saddle(p:Face→ℝ)(st:StationaryData p S.D)(v:LieDomain):
    Tendsto (fun m:ℕ=>S.relative p (zoom m • v)^m) atTop (𝓝 (Complex.exp (hessian (S.action p) v v/2))):=by
  have h:=path_blowup (S.action p) (S.action_smooth p) (S.action_zero p) (S.action_gradient_zero p st) v
  have T:Tendsto (fun m:ℕ=>zoom m • v) atTop (𝓝 0):=by simpa only [zero_smul] using zoom_limit.smul_const v
  apply (Complex.continuous_exp.continuousAt.tendsto.comp h).congr'
  filter_upwards [T.eventually (S.local_exp p)] with m eq
  simp only [Function.comp_apply,eq,Complex.exp_natCast_mul]
#print axioms relative_bounded
#print axioms pointwise_saddle
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration

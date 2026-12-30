import LQG.Phenomenology.ShellDustClock
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Late cosmological expansion in physical proper time
The conserved, outward dust shell has x(t)^3/(t² log(t/R))→3R/2,
not the radiation expansion x∝t^{1/2}, nor strict dust x∝t^{2/3}.
Time is measured from the radius x=eR; a finite change of that
origin does not enter the leading parametric equivalent. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem elapsed_future {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):Tendsto (elapsed M R C) atTop atTop:=by
  have h:=(basic_clock_ratio M R C hR hm hC).pos_mul_atTop (by positivity) model_unbounded
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  exact div_mul_cancel₀ _ (show clockModel l≠0 from (div_pos (exp_pos _) (sqrt_pos.mpr hl)).ne')

theorem log_clock_equivalent {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):
    Tendsto (fun l:ℝ=>log (elapsed M R C l/R)/l) atTop (𝓝 (3/2)):=by
  have hb:=(basic_clock_ratio M R C hR hm hC).div_const R
  have hq:=(hb.log (by positivity)).div_atTop (tendsto_id (α:=ℝ))
  have hh:Tendsto (fun l:ℝ=>log l/l) atTop (𝓝 0):=by
    simpa using (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero
  have h:=(hq.add_const (3/2:ℝ)).sub (hh.div_const 2)
  simp only [zero_add,zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(elapsed_future hR hm hC).eventually_gt_atTop 0] with l hl ht
  have hw:0<clockModel l:=div_pos (exp_pos _) (sqrt_pos.mpr hl)
  have hlog:log (elapsed M R C l/R)=log ((elapsed M R C l/clockModel l)/R)+((3/2)*l-log l/2):=by
    rw [Real.log_div ht.ne' hR.ne',Real.log_div (div_pos ht hw).ne' hR.ne',Real.log_div ht.ne' hw.ne']
    unfold clockModel
    rw [Real.log_div (exp_pos _).ne' (sqrt_pos.mpr hl).ne',Real.log_exp,Real.log_sqrt hl.le];ring
  rw [hlog];simp only [id_eq];field_simp;ring

theorem elapsed_scale {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):
    Tendsto (fun l:ℝ=>(R*exp l)^3/(elapsed M R C l^2*log (elapsed M R C l/R))) atTop (𝓝 (3*R/2)):=by
  have hb:=basic_clock_ratio M R C hR hm hC
  have h:=tendsto_const_nhds (x:=R^3) |>.div ((hb.pow 2).mul (log_clock_equivalent hR hm hC)) (by positivity)
  have ea:R^3/((2*R/3)^2*(3/2))=3*R/2:=by field_simp [hR.ne']
  rw [ea] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  have hE:exp ((3/2)*l)^2=exp l^3:=by
    rw [sq,pow_succ,sq,←exp_add,←exp_add,←exp_add];congr 1;ring
  change R^3/((elapsed M R C l/(exp ((3/2)*l)/sqrt l))^2*(log (elapsed M R C l/R)/l))=_
  rw [div_pow,div_pow,hE,sq_sqrt hl.le];field_simp

theorem past_linear (M R C:ℝ) {l:ℝ}(hl:l≤1):elapsed M R C l=(l-1)*clockIntegrand M R C 1:=by
  unfold elapsed
  have he:(∫ t in (1:ℝ)..l,clockIntegrand M R C t)=∫ _ in (1:ℝ)..l,clockIntegrand M R C 1:=by
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_ge hl] at hx;unfold clockIntegrand;rw [max_eq_right hx.2,max_self]
  rw [he,intervalIntegral.integral_const,smul_eq_mul]

theorem elapsed_surj {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):Function.Surjective (elapsed M R C):=by
  have hp:0<clockIntegrand M R C 1:=by
    unfold clockIntegrand;rw [max_self];apply div_pos (mul_pos hR (exp_pos _)) (positive_speed_junction hR hm hC (Real.one_lt_exp_iff.mpr (by norm_num))).1
  have ht:Tendsto (fun t:ℝ=>t-1) atBot atBot:=tendsto_atBot_add_const_right _ _ tendsto_id
  have hb:Tendsto (elapsed M R C) atBot atBot:=by
    apply (ht.atBot_mul_const hp).congr';filter_upwards [eventually_le_atBot (1:ℝ)] with l hl;exact (past_linear M R C hl).symm
  exact (continuous_iff_continuousAt.mpr (fun l=>(elapsed_deriv hR hm hC l).continuousAt)).surjective (elapsed_future hR hm hC) hb

def clockIso {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):ℝ≃oℝ:=
  (elapsed_strictMono hR hm hC).orderIsoOfSurjective _ (elapsed_surj hR hm hC)

def expandingRadius {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C)(t:ℝ):ℝ:=R*exp ((clockIso hR hm hC).symm t)

theorem speed_of_radius {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C){t:ℝ}(ht:0<t):
  let L:=(clockIso hR hm hC).symm t
  HasDerivAt (expandingRadius hR hm hC) (dustSpeed M R C (exp L)) t ∧
  positiveRoot M R (expandingRadius hR hm hC t) (dustSpeed M R C (exp L)) (dustSigma R C (exp L)):=by
  let e:=clockIso hR hm hC
  let l:=e.symm t
  have hI:e 1=0:=by change elapsed M R C 1=0;simp [elapsed]
  have hl:1<l:=by apply e.lt_iff_lt.mp;rw [hI,e.apply_symm_apply];exact ht
  have hE:1<exp l:=Real.one_lt_exp_iff.mpr (by linarith)
  have hp:=positive_speed_junction hR hm hC hE
  have hD:HasDerivAt e (clockIntegrand M R C l) l:=elapsed_deriv hR hm hC l
  have hpos:0<clockIntegrand M R C l:=by
    unfold clockIntegrand;rw [max_eq_left hl.le];exact div_pos (mul_pos hR (exp_pos _)) hp.1
  have hi:HasDerivAt (fun t:ℝ=>e.symm t) (clockIntegrand M R C l)⁻¹ t:=
    hD.of_local_left_inverse e.symm.continuous.continuousAt hpos.ne' <| Eventually.of_forall e.apply_symm_apply
  refine ⟨?_,hp.2⟩
  convert hi.exp.const_mul R using 1 <;> try rfl
  change dustSpeed M R C (exp l)=R*(exp l*(clockIntegrand M R C l)⁻¹)
  unfold clockIntegrand;rw [max_eq_left hl.le];field_simp [hR.ne',(exp_pos l).ne']

theorem cosmic_scale {M R C:ℝ}(hR:0<R)(hm:R<M)(hC:0≤C):
    Tendsto (fun t:ℝ=>(expandingRadius hR hm hC t)^3/(t^2*log (t/R))) atTop (𝓝 (3*R/2)):=by
  let e:=clockIso hR hm hC
  have h:=(elapsed_scale hR hm hC).comp e.symm.tendsto_atTop
  apply h.congr;intro t
  change (R*exp (e.symm t))^3/((e (e.symm t))^2*log (e (e.symm t)/R))=_
  rw [e.apply_symm_apply];rfl

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.speed_of_radius
#print axioms LQG.Phenomenology.ShellJunction.cosmic_scale

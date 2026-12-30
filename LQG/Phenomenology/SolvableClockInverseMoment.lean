import LQG.Phenomenology.SolvableClockFrontChange
import LQG.Phenomenology.SolvableClockPoissonMultiplier

/-! # An inverse cubic front moment, not just weak convergence of its CDF
The early tail is enhanced by the cube of the clock-front position.
The explicit exponential quantile bounds provide an integrable majorant.
The singular point t=s is excluded by an explicit fixed cutoff. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def resolventTail (s t:ℝ):ℝ:=t/(t^2-s^2)^2

theorem center_positive(n:ℕ):0<centerTime n:=by apply log_pos;have h:=Nat.cast_nonneg (α:=ℝ) n;linarith

private theorem tail_factor {s t C:ℝ}(ht:0<t):C^3*resolventTail s t=(C/t)^3/(1-(s/t)^2)^2:=by unfold resolventTail;field_simp [ht.ne']

private theorem tail_control {n:ℕ}{s R v:ℝ}(hv:0<v)(hR:0<R)(hs:2*|s|≤R)(ht:R≤timeQ n v):
    ‖centerTime n^3*resolventTail s (timeQ n v)‖≤4*(1+2*v/R)^3:=by
  let t:=timeQ n v;have hp:0<t:=hR.trans_le ht
  have hratio:|s/t|≤1/2:=by rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp (by norm_num)];linarith
  have hsq:(s/t)^2≤(1/2:ℝ)^2:=by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hratio 2)
  have hd:1/2≤1-(s/t)^2:=by linarith
  have hd2:(1/2:ℝ)^2≤(1-(s/t)^2)^2:=pow_le_pow_left₀ (by norm_num) hd 2
  rw [tail_factor hp,Real.norm_eq_abs,abs_of_nonneg (by positivity [center_positive n])]
  change (centerTime n/t)^3/(1-(s/t)^2)^2≤_
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<1-(s/t)^2))).mpr
  apply (pow_le_pow_left₀ (div_nonneg (center_positive n).le hp.le) (early_weight_bound hv hR ht) 3).trans
  nlinarith [mul_nonneg (show 0≤(1+2*v/R)^3 by positivity) (show 0≤4*(1-(s/t)^2)^2-1 by nlinarith [hd2])]

private theorem envelope (R:ℝ):IntegrableOn (fun v:ℝ=>4*Real.exp (-v)*(1+2*v/R)^3) (Ioi 0):=by
  have hi(m:ℕ):IntegrableOn (fun v:ℝ=>v^m*Real.exp (-v)) (Ioi 0):=by
    apply (laplace_integrable m (a:=1) (by norm_num)).norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;rw [laplace_norm m 1 (show 0≤v from hv.le)];simp
  have H:=((((hi 0).const_mul 4).add ((hi 1).const_mul (24/R))).add ((hi 2).const_mul (48/R^2))).add ((hi 3).const_mul (32/R^3))
  apply H.congr;apply Eventually.of_forall;intro v;simp only [Pi.add_apply,pow_zero,one_mul,pow_one];ring

def cutIntegrand (n:ℕ)(s R:ℝ):ℝ→ℝ:=(Ioo 0 (front n R)).indicator fun v=>exp (-v)*(centerTime n^3*resolventTail s (timeQ n v))

theorem true_inverse_moment (s:ℝ){R:ℝ}(hR:0<R)(hgap:2*|s|≤R):
    Tendsto (fun n=>(siteWeight n/2)*centerTime n^3*(∫t in Ioi R,responseSite n t*resolventTail s t)) atTop (𝓝 1):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have sm (n:ℕ):AEStronglyMeasurable (cutIntegrand n s R) μ:=by apply Measurable.aestronglyMeasurable;unfold cutIntegrand;apply Measurable.indicator _ measurableSet_Ioo;unfold timeQ resolventTail inlet;fun_prop
  have hm(n:ℕ):∀ᵐ v ∂μ,‖cutIntegrand n s R v‖≤4*exp (-v)*(1+2*v/R)^3:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;change 0<v at hv
    by_cases hvR:v∈Ioo 0 (front n R)
    · obtain ⟨t,ht,he⟩:= (show v∈front n '' Ioi R by rw [front_image n hR];exact hvR)
      have ht':R≤timeQ n v:=by rw [←he,quantile_front n (hR.trans ht)];exact ht.le
      rw [cutIntegrand,indicator_of_mem hvR,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      have H:=mul_le_mul_of_nonneg_left (tail_control hv hR hgap ht') (exp_pos (-v)).le
      linarith only [H]
    · rw [cutIntegrand,indicator_of_notMem hvR,norm_zero];positivity
  have hl:∀ᵐ v ∂μ,Tendsto (fun n=>cutIntegrand n s R v) atTop (𝓝 (exp (-v))):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;change 0<v at hv
    have hq:=quantile_infty hv;have ht:=relative_quantile hv
    have hsq: Tendsto (fun n=>1-(s/timeQ n v)^2) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((hq.const_div_atTop s).pow 2)
    have H:=((ht.pow 3).div (hsq.pow 2) (by norm_num)).const_mul (exp (-v));simp only [one_pow,div_one,mul_one] at H
    apply H.congr';filter_upwards [hq.eventually_gt_atTop R] with n hn
    have hmem:v∈Ioo 0 (front n R):=⟨hv,by rw [←front_quantile n hv];exact front_decreasing n hR (hR.trans hn) hn⟩
    rw [cutIntegrand,indicator_of_mem hmem,tail_factor (hR.trans hn)];rfl
  have HD:=tendsto_integral_of_dominated_convergence (μ:=μ) _ sm (envelope R) hm hl
  rw [show (∫v,exp (-v) ∂μ)=1 from integral_exp_neg_Ioi_zero] at HD
  apply HD.congr;intro n
  rw [cutIntegrand,integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,←front_substitute n hR (fun t=>centerTime n^3*resolventTail s t),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t _;ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.true_inverse_moment

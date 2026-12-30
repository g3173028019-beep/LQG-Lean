import LQG.Phenomenology.SolvableClockInverseMoment

/-! # Bounded observables on the actual outgoing clock front
For a fixed cutoff R>0, arbitrary integer inverse radial power d, and a
bounded measurable front observable g with limiting value L, the normalized
response tends to L after the exact power of log(4N). This controls coherent
cancellations for which the leading cubic clock signal vanishes. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

private theorem exp_poly (r:ℝ)(d m:ℕ):IntegrableOn (fun v:ℝ=>v^m*(1+r*v)^d*exp (-v)) (Ioi 0):=by
  induction d generalizing m with
  | zero=>
      apply (laplace_integrable m (a:=1) (by norm_num)).norm.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [laplace_norm m 1 (show 0≤v from hv.le)];simp
  | succ d ih=>
      apply ((ih m).add ((ih (m+1)).const_mul r)).congr
      apply Eventually.of_forall;intro v;simp only [Pi.add_apply,pow_succ];ring

theorem inverse_front {g:ℝ→ℝ} (d:ℕ) {R K L:ℝ}(hR:0<R)(hK:0≤K)(gm:Measurable g)
    (gb:∀ t,R≤t→‖g t‖≤K)(gl:Tendsto g atTop (𝓝 L)):
    Tendsto (fun n=>(siteWeight n/2)*centerTime n^d*(∫t in Ioi R,responseSite n t*(g t/t^d))) atTop (𝓝 L):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let F (n:ℕ):ℝ→ℝ:=(Ioo 0 (front n R)).indicator (fun v=>exp (-v)*((centerTime n/timeQ n v)^d*g (timeQ n v)))
  have sm(n:ℕ):AEStronglyMeasurable (F n) μ:=by
    apply Measurable.aestronglyMeasurable;apply Measurable.indicator _ measurableSet_Ioo;unfold timeQ inlet;fun_prop
  have dom:IntegrableOn (fun v:ℝ=>K*((1+2*v/R)^d*exp (-v))) (Ioi 0):=by
    apply ((exp_poly (2/R) d 0).const_mul K).congr;apply Eventually.of_forall;intro v;simp only [pow_zero,one_mul];ring
  have hm(n:ℕ):∀ᵐ v ∂μ,‖F n v‖≤K*((1+2*v/R)^d*exp (-v)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;change 0<v at hv
    by_cases hvR:v∈Ioo 0 (front n R)
    · obtain ⟨t,ht,he⟩:=(show v∈front n '' Ioi R by rw [front_image n hR];exact hvR)
      have ht':R≤timeQ n v:=by rw [←he,quantile_front n (hR.trans ht)];exact ht.le
      have hp:=hR.trans_le ht'
      rw [show F n v=_ from indicator_of_mem hvR _,norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
          Real.norm_of_nonneg (pow_nonneg (div_nonneg (center_positive n).le hp.le) _)]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (div_nonneg (center_positive n).le hp.le) (early_weight_bound hv hR ht') d) (gb _ ht') (norm_nonneg _) (by positivity : 0≤(1+2*v/R)^d)) (exp_pos (-v)).le]
    · rw [show F n v=0 from indicator_of_notMem hvR _,norm_zero];positivity
  have hl:∀ᵐ v ∂μ,Tendsto (fun n=>F n v) atTop (𝓝 (exp (-v)*L)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;change 0<v at hv
    have hi:=quantile_infty hv
    have T:=(((relative_quantile hv).pow d).mul (gl.comp hi)).const_mul (exp (-v));simp only [one_pow,one_mul] at T
    apply T.congr';filter_upwards [hi.eventually_gt_atTop R] with n hn
    have hmem:v∈Ioo 0 (front n R):=⟨hv,by rw [←front_quantile n hv];exact front_decreasing n hR (hR.trans hn) hn⟩
    dsimp only [F,Function.comp_apply];rw [indicator_of_mem hmem]
  have H:=tendsto_integral_of_dominated_convergence (μ:=μ) _ sm dom hm hl
  rw [integral_mul_const,show (∫v,exp (-v) ∂μ)=1 from integral_exp_neg_Ioi_zero,one_mul] at H
  apply H.congr;intro n
  unfold F;rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,
    ←front_substitute n hR (fun t=>(centerTime n/t)^d*g t),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t _;dsimp only;rw [div_pow];ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.inverse_front

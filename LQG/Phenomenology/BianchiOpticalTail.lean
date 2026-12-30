import LQG.Phenomenology.BianchiKasnerMemory
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Affine optics: the physical event-horizon radius, not a Hubble-radius proxy
For any smooth logarithmic axial scale f=log a with true future Hubble
rate f'→H>0, the comoving light distance is the convergent tail of 1/a.
Its product with a tends to 1/H. Finite-time equality is not assumed. -/
namespace LQG.Phenomenology.AxisOptics
open LQG.Phenomenology.VolumeClock
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def inverseScale (f:ℝ→ℝ)(t:ℝ):ℝ:=rexp (-f t)
def lightTail (f:ℝ→ℝ)(t:ℝ):ℝ:=∫r in Ioi t,inverseScale f r
def radius (f:ℝ→ℝ)(t:ℝ):ℝ:=rexp (f t)*lightTail f t

theorem linear_rate {f F:ℝ→ℝ}{H:ℝ}(df:∀t,HasDerivAt f (F t) t)(dlim:Tendsto F atTop (𝓝 H)):
    Tendsto (fun t:ℝ=>f t/t) atTop (𝓝 H):=by
  have h:Tendsto (fun t:ℝ=>f (-t)/(-t)) atBot (𝓝 H):=by
    apply diverging_past (F:=fun t=> -F (-t)) (G:=fun _=>(-1:ℝ))
    · intro t;have hd:HasDerivAt (fun x:ℝ=>-x) (-1) t:=(hasDerivAt_id t).neg
      simpa [Function.comp_def] using (df (-t)).comp t hd
    · exact Eventually.of_forall (fun t=>(hasDerivAt_id t).neg)
    · exact Eventually.of_forall (fun _=>by norm_num)
    · exact tendsto_neg_atBot_atTop
    · simpa [Function.comp_def] using dlim.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h.comp tendsto_neg_atTop_atBot

theorem inverse_facts {f F:ℝ→ℝ}{H:ℝ}(hH:0<H)(df:∀t,HasDerivAt f (F t) t)(dlim:Tendsto F atTop (𝓝 H)):
    (∀t,IntegrableOn (inverseScale f) (Ioi t)) ∧ Tendsto (inverseScale f) atTop (𝓝 0):=by
  have hc:Continuous (inverseScale f):=Real.continuous_exp.comp (continuous_iff_continuousAt.mpr (fun t=>(df t).continuousAt)).neg
  have hlin:∀ᶠ t in atTop,(H/2)*t≤f t:=by
    filter_upwards [(linear_rate df dlim).eventually_const_lt (show H/2<H by linarith),eventually_gt_atTop (0:ℝ)] with t hr ht
    exact ((lt_div_iff₀ ht).mp hr).le
  have hF:Tendsto f atTop atTop:=tendsto_atTop_mono' atTop hlin (tendsto_id.const_mul_atTop (show 0<H/2 by positivity))
  have hf:Tendsto (inverseScale f) atTop (𝓝 0):= Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hF)
  refine ⟨?_,hf⟩
  obtain ⟨T,hT⟩:=eventually_atTop.mp hlin
  have htail:IntegrableOn (inverseScale f) (Ioi T):=by
    apply (integrableOn_exp_mul_Ioi (a:= -(H/2)) (by linarith) T).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [inverseScale,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply Real.exp_le_exp.mpr;linarith [hT t ht.le]
  intro t;by_cases ht:T≤t
  · exact htail.mono_set (Ioi_subset_Ioi ht)
  · have ht':t≤T:=le_of_not_ge ht
    rw [←Ioc_union_Ioi_eq_Ioi ht']
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union htail

theorem tail_derivative {f:ℝ→ℝ}(hc:Continuous (inverseScale f))(hi:∀t,IntegrableOn (inverseScale f) (Ioi t))(t:ℝ):
    HasDerivAt (lightTail f) (-inverseScale f t) t:=by
  have H:(lightTail f)=(fun s:ℝ=>(∫x in Ioi (0:ℝ),inverseScale f x)-(∫x in (0:ℝ)..s,inverseScale f x)):=by
    funext s;have hh:=intervalIntegral.integral_interval_add_Ioi (hi 0) (hi s);unfold lightTail;linarith
  rw [H];simpa using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub (∫x in Ioi (0:ℝ),inverseScale f x)

theorem metric_horizon {f F:ℝ→ℝ}{H:ℝ}(hH:0<H)(df:∀t,HasDerivAt f (F t) t)(dlim:Tendsto F atTop (𝓝 H)):
    Tendsto (radius f) atTop (𝓝 H⁻¹):=by
  obtain ⟨hin,hin0⟩:=inverse_facts hH df dlim
  have hd (t:ℝ):HasDerivAt (inverseScale f) (-(F t)*inverseScale f t) t:=by
    convert! (df t).neg.exp using 1;unfold inverseScale;simp only [Pi.neg_apply];ring
  have hc:=continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  have ht:Tendsto (lightTail f) atTop (𝓝 0):=tendsto_integral_Ioi_zero (f:=inverseScale f) tendsto_id
  have hr:Tendsto (fun t=> (-inverseScale f t)/(-(F t)*inverseScale f t)) atTop (𝓝 H⁻¹):=by
    apply (dlim.inv₀ hH.ne').congr;intro t
    have hp:0 < inverseScale f t:=exp_pos _;field_simp [hp.ne']
  have h:=HasDerivAt.lhopital_zero_atTop (Eventually.of_forall (tail_derivative hc hin))
    (Eventually.of_forall hd) ((dlim.eventually_const_lt hH).mono (fun t ht=>mul_ne_zero (neg_ne_zero.mpr ht.ne') (exp_pos _).ne')) ht hin0 hr
  apply h.congr;intro t;unfold radius inverseScale;rw [Real.exp_neg,div_inv_eq_mul,mul_comm]

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.metric_horizon

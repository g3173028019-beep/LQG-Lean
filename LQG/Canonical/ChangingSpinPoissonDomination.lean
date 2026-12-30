import LQG.Canonical.ChangingSpinStieltjes
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! A reusable passage from upper-half-plane bounds to inequalities of real
spectral measures. Closed balls centered at points of an arbitrary test set
are a fine Besicovitch family; no differentiability of densities is assumed. -/
namespace LQG.Canonical.ChangingSpinTree.PoissonOrder
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Interval
def response (μ:Measure ℝ) (r x:ℝ):ℝ:=∫t,poisson x r t ∂μ
theorem continuous_response (μ:Measure ℝ) [IsFiniteMeasure μ] {r:ℝ} (hr:0<r) :
    Continuous (response μ r):=by
  apply continuous_of_dominated (bound:=fun _=>1/r)
  · intro c;exact (poisson_integrable μ c hr).aestronglyMeasurable
  · intro c;exact Eventually.of_forall fun t=>by
      rw [Real.norm_eq_abs,abs_of_pos (poisson_pos c t hr)];exact poisson_top c t hr
  · exact integrable_const _
  · exact Eventually.of_forall fun t=>by
      unfold poisson
      apply continuous_const.div (by fun_prop)
      intro c;exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr)).ne'
theorem local_mass (μ:Measure ℝ) [IsFiniteMeasure μ] (c:ℝ) {r:ℝ} (hr:0<r) :
    μ.real (closedBall c r)≤(2*r)*response μ r c:=by
  rw [Real.closedBall_eq_Icc]
  have hi:=poisson_integrable μ c hr
  have h:μ.real (Icc (c-r) (c+r))*(1/(2*r))≤response μ r c:=calc
    _=∫_ in Icc (c-r) (c+r), (1/(2*r)) ∂μ:=by rw [setIntegral_const,smul_eq_mul]
    _≤∫t in Icc (c-r) (c+r),poisson c r t ∂μ:=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Icc
        fun _ ht=>poisson_inside hr ht
    _≤_:=setIntegral_le_integral hi (Eventually.of_forall fun t=>(poisson_pos c t hr).le)
  rw [one_div,←div_eq_mul_inv] at h
  simpa only [mul_comm] using (div_le_iff₀ (show 0<2*r by positivity)).mp h
theorem ball_compare (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (s:Set ℝ) (h:∀x∈s,∀ᶠ r in 𝓝[>] (0:ℝ), μ (closedBall x r)≤ν (closedBall x r)) :
    μ s≤ν s:=by
  apply (Besicovitch.vitaliFamily μ).measure_le_of_frequently_le ν
    (Measure.AbsolutelyContinuous.rfl) s
  intro x hx
  exact (Besicovitch.tendsto_filterAt μ x).frequently (h x hx).frequently
theorem subset_dom (μ:Measure ℝ) [IsFiniteMeasure μ] {K:ℝ} (hK:0≤K) (s:Set ℝ)
    (h:∀x∈s,∀ᶠ r in 𝓝[>] (0:ℝ), response μ r x≤K) :
    μ s≤(ENNReal.ofReal K • (volume:Measure ℝ)) s:=by
  haveI: IsLocallyFiniteMeasure (ENNReal.ofReal K • (volume:Measure ℝ)) :=
    volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  apply ball_compare μ _ s
  intro x hx;filter_upwards [h x hx,self_mem_nhdsWithin] with r hb hr
  change 0<r at hr
  have a:μ.real (closedBall x r)≤K*(2*r):=(local_mass μ x hr).trans (by nlinarith only [mul_le_mul_of_nonneg_left hb (show 0≤2*r by positivity)])
  rw [Measure.smul_apply,smul_eq_mul,Real.closedBall_eq_Icc,Real.volume_Icc,show x+r-(x-r)=2*r by ring]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal (by positivity)]
  simpa only [Real.closedBall_eq_Icc,measureReal_def] using a
#print axioms subset_dom
end
end LQG.Canonical.ChangingSpinTree.PoissonOrder

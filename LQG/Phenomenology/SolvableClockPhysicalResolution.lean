import LQG.Phenomenology.SolvableClockMomentAnalytic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The published Hilbert resolution versus the analytic representative
The sole expansion input is norm convergence of finite site sums in
L²(w dk) on k>0 (Craig, 1207.5601v3, §III). No pointwise convergence
of the physical basis expansion is an input. A finite positive moment
then uniquely selects the analytic continuation of any spectrum that
has an analytic positive-half-line formula in a disk about zero. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.ClockReturn.Site Real Complex Metric Set Filter MeasureTheory Finset
open scoped Topology ENNReal
noncomputable section

def physicalMeasure:Measure ℝ:=(volume.restrict (Ioi (0:ℝ))).withDensity (fun x=>ENNReal.ofReal (firstWeight x))
def partialSpectrum (c:ℕ→ℂ)(N:ℕ)(x:ℝ):ℂ:=∑n∈range N,c n*mode (x:ℂ) n
def SpectralResolution (c:ℕ→ℂ)(f:ℂ→ℂ):Prop:=
  Tendsto (fun n=>eLpNorm (partialSpectrum c n - fun x:ℝ=>f (x:ℂ)) 2 physicalMeasure) atTop (𝓝 0)

theorem ae_positive {P:ℝ→Prop}(h:∀ᵐ x ∂physicalMeasure,P x):∀ᵐ x:ℝ,0<x→P x:=by
  have hm:Measurable (fun x=>ENNReal.ofReal (firstWeight x)):=by unfold firstWeight;fun_prop
  rw [physicalMeasure,ae_withDensity_iff hm,ae_restrict_iff' measurableSet_Ioi] at h
  filter_upwards [h] with x hx;intro hpos
  apply hx hpos
  exact (ENNReal.ofReal_pos.mpr (div_pos (by positivity) (Real.sinh_pos_iff.mpr (mul_pos pi_pos hpos)))).ne'

theorem spectral_representative {a:ℝ}{c:ℕ→ℂ}{f:ℂ→ℂ}(ha:0<a)(hc:FinMoment a c)(hf:SpectralResolution c f):
    ∀ᵐ x:ℝ,0<x→x<radius a→spectrum c x=f x:=by
  obtain ⟨ns,hns,hx⟩:=(tendstoInMeasure_of_tendsto_eLpNorm (by norm_num:(2:ℝ≥0∞)≠0) hf).exists_seq_tendsto_ae'
  filter_upwards [ae_positive hx] with x H;intro hpos hlt
  have hz:(x:ℂ)∈ball 0 (radius a):=by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos];exact hlt
  exact tendsto_nhds_unique (((terms_summable ha hc hz).hasSum.tendsto_sum_nat).comp hns) (H hpos)

theorem continued_physical {a:ℝ}{c:ℕ→ℂ}{f:ℂ→ℂ}(ha:0<a)(hc:FinMoment a c)(hf:SpectralResolution c f)
    (han:AnalyticOnNhd ℂ f (ball 0 (radius a))):EqOn (spectrum c) f (ball 0 (radius a)):=by
  have hr:=(radius_facts ha).1
  apply (spectral_analytic ha hc).eqOn_of_preconnected_of_mem_closure han (convex_ball (0:ℂ) (radius a)).isPreconnected (mem_ball_self hr)
  apply Metric.mem_closure_iff.mpr;intro e he
  let d:=min (radius a) e;have hd:0<d:=lt_min hr he
  have hnon:volume (Ioo (0:ℝ) d)≠0:=by rw [Real.volume_Ioo,sub_zero];exact (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨x,hx,H⟩:=((frequently_ae_mem_iff.mpr hnon).and_eventually (spectral_representative ha hc hf)).exists
  have h0:0<x:=hx.1
  refine ⟨(x:ℂ),⟨H h0 (hx.2.trans_le (min_le_left _ _)),?_⟩,?_⟩
  · simpa only [mem_singleton_iff,Ne,Complex.ofReal_eq_zero] using h0.ne'
  · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
    exact hx.2.trans_le (min_le_right _ _)

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.continued_physical

import LQG.Canonical.ChangingSpinPhysicalLaw
import LQG.Phenomenology.QuantumDensityStieltjesWindows
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Interval
theorem invert_step(μ:Measure ℝ)(ac:μ≪volume)(a b:ℝ)(hab:a<b):
    ∀ᵐ t ∂μ,Tendsto (fun n=>LQG.Phenomenology.DensityInversion.stepVal n a b t) atTop (𝓝 ((Ioo a b).indicator (fun _=>π) t)):=by
  filter_upwards [ac.ae_le ((volume:Measure ℝ).ae_ne a),ac.ae_le ((volume:Measure ℝ).ae_ne b)] with t ha hb
  have h:=(LQG.Phenomenology.DensityInversion.arctan_step (sub_ne_zero.mpr hb.symm)).sub (LQG.Phenomenology.DensityInversion.arctan_step (sub_ne_zero.mpr ha.symm))
  rcases lt_or_gt_of_ne ha with h'|h'
  · have hh:=h'.trans hab;rw [if_pos (sub_pos.mpr hh),if_pos (sub_pos.mpr h'),sub_self] at h
    rw [Set.indicator_of_notMem (show t∉Ioo a b from fun p=>p.1.not_gt h')];exact h
  · rcases lt_or_gt_of_ne hb with h''|h''
    · rw [if_pos (sub_pos.mpr h''),if_neg (not_lt.mpr (sub_nonpos.mpr h'.le)),show π/2- -(π/2)=π by ring] at h
      rw [Set.indicator_of_mem (show t∈Ioo a b from ⟨h',h''⟩)];exact h
    · rw [if_neg (not_lt.mpr (sub_nonpos.mpr h''.le)),if_neg (not_lt.mpr (sub_nonpos.mpr h'.le)),sub_self] at h
      rw [Set.indicator_of_notMem (show t∉Ioo a b from fun p=>p.2.not_gt h'')];exact h
theorem band_swap(μ:Measure ℝ)[IsFiniteMeasure μ](a b:ℝ)(hab:a≤b)(n:ℕ):
    (∫x in a..b,∫t,poisson x (LQG.Phenomenology.DensityInversion.height n) t ∂μ)=∫t,LQG.Phenomenology.DensityInversion.stepVal n a b t ∂μ:=by
  let r:=LQG.Phenomenology.DensityInversion.height n;let ν:Measure ℝ:=volume.restrict (Ioc a b)
  let f:=fun x t:ℝ=>LQG.Phenomenology.DensityInversion.poisson r x t
  haveI:IsFiniteMeasure ν:=Real.isFiniteMeasure_restrict_Ioc _ _
  have hr:0<r:=LQG.Phenomenology.DensityInversion.height_pos n
  have bridge(x t:ℝ):poisson x r t=f x t:=by unfold poisson f LQG.Phenomenology.DensityInversion.poisson;rw [show (t-x)^2=(x-t)^2 by ring]
  have cont:Continuous (Function.uncurry f):=by
    apply continuous_const.div₀ (by fun_prop);intro p;exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr)).ne'
  have hi:Integrable (Function.uncurry f) (ν.prod μ):=(integrable_const (1/r)).mono' cont.aestronglyMeasurable (Eventually.of_forall fun p=>LQG.Phenomenology.DensityInversion.poisson_bound hr p.1 p.2)
  rw [intervalIntegral.integral_of_le hab];change (∫x,∫t,poisson x r t ∂μ ∂ν)=_
  simp_rw [bridge];rw [integral_integral_swap hi];apply integral_congr_ae;apply Eventually.of_forall;intro t
  change (∫x in Ioc a b,LQG.Phenomenology.DensityInversion.poisson r x t)=_;rw [←intervalIntegral.integral_of_le hab];exact LQG.Phenomenology.DensityInversion.poisson_integral a b t n
theorem measured_band(μ:Measure ℝ)[IsFiniteMeasure μ](ac:μ≪volume)(a b:ℝ)(hab:a<b):
    Tendsto (fun n=>∫x in a..b,∫t,poisson x (LQG.Phenomenology.DensityInversion.height n) t ∂μ) atTop (𝓝 (μ.real (Ioo a b)*π)):=by
  simp_rw [band_swap μ a b hab.le]
  have h:=tendsto_integral_of_dominated_convergence (μ:=μ) (fun _:ℝ=>π) (F:=fun n t=>LQG.Phenomenology.DensityInversion.stepVal n a b t) (f:=(Ioo a b).indicator (fun _=>π))
    (fun n=>by have hc:Continuous (fun t=>LQG.Phenomenology.DensityInversion.stepVal n a b t):=by unfold LQG.Phenomenology.DensityInversion.stepVal;fun_prop
               exact hc.aestronglyMeasurable) (integrable_const _) (fun n=>Eventually.of_forall (fun t=>by
      rw [Real.norm_eq_abs,abs_le];unfold LQG.Phenomenology.DensityInversion.stepVal
      constructor <;> linarith [arctan_lt_pi_div_two ((b-t)*((n:ℝ)+1)),arctan_lt_pi_div_two ((a-t)*((n:ℝ)+1)),neg_pi_div_two_lt_arctan ((b-t)*((n:ℝ)+1)),neg_pi_div_two_lt_arctan ((a-t)*((n:ℝ)+1))])) (invert_step μ ac a b hab)
  simpa only [integral_indicator_const _ measurableSet_Ioo,smul_eq_mul] using h
#print axioms measured_band
end
end LQG.Canonical.ChangingSpinTree

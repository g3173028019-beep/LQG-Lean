import LQG.Canonical.ChangingSpinSpectralDensity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
/-! Positive-constraint projection followed by the square root, not the signed bare-vertex time flow. Time is in Fourier cycles (angular time divided by 2π). -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
noncomputable def clockMeasure (μ:Measure ℝ):Measure ℝ := (μ.restrict (Ioi 0)).map Real.sqrt
theorem frequency_ac {μ:Measure ℝ} (h:μ≪volume):clockMeasure μ≪volume:=by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  have sq:DifferentiableOn ℝ (fun t:ℝ=>t^2) s:=differentiable_id.pow 2 |>.differentiableOn
  have hn:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume sq hs0
  rw [clockMeasure,Measure.map_apply Real.continuous_sqrt.measurable hs,
    Measure.restrict_apply (Real.continuous_sqrt.measurable hs)]
  apply h
  apply measure_mono_null _ hn
  rintro y ⟨hy,hy'⟩
  exact ⟨Real.sqrt y,hy,Real.sq_sqrt (le_of_lt hy')⟩
def phase (t x:ℝ):ℂ := (𝐞 (-(x*t)):ℂ)
theorem phase_cont (t:ℝ):Continuous (phase t):=by
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp ((continuous_id.mul continuous_const).neg))
theorem decay_of_ac (ν:Measure ℝ)[IsFiniteMeasure ν](h:ν≪volume):
    Tendsto (fun t:ℝ=>∫x,phase t x ∂ν) (cocompact ℝ) (𝓝 0):=by
  let f:ℝ→ℂ:=fun x=>(ν.rnDeriv volume x).toReal
  have eq:(fun t:ℝ=>∫x,phase t x ∂ν)=fun t:ℝ=>∫x:ℝ,𝐞 (-(x*t)) • f x:=by
    funext t
    rw [←integral_rnDeriv_smul (f:=phase t) h]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by simp only [phase,f,Circle.smul_def,smul_eq_mul,Complex.real_smul];ring
  rw [eq]
  exact Real.tendsto_integral_exp_smul_cocompact f
/-- Return amplitude of the positive-frequency part of the bare graph. -/
theorem clock_return_decay(g:ℝ)(μ:Measure ℝ)[IsFiniteMeasure μ](hs:Stieltjes g μ):
    Tendsto (fun t:ℝ=>∫x in Ioi 0,phase t (Real.sqrt x) ∂μ) (cocompact ℝ) (𝓝 0):=by
  haveI : IsFiniteMeasure (clockMeasure μ):=by unfold clockMeasure;infer_instance
  have h:=decay_of_ac (clockMeasure μ) (frequency_ac (bare_ac g μ hs))
  have eq(t:ℝ):(∫x,phase t x ∂clockMeasure μ)=∫x in Ioi 0,phase t (Real.sqrt x) ∂μ:=
    integral_map Real.continuous_sqrt.aemeasurable (phase_cont t).aestronglyMeasurable
  simpa only [eq] using h
theorem positive_bare_weight {μ:Measure ℝ} (hp:0<∫t:ℝ,t ∂μ):μ (Ioi 0)≠0:=by
  intro hz
  have h:∀ᵐ t:ℝ ∂μ,t≤0:=by
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro t ht
    exact lt_of_not_ge ht
  exact (not_lt_of_ge (integral_nonpos_of_ae (f:=fun t:ℝ=>t) h)) hp
#print axioms frequency_ac
#print axioms clock_return_decay
#print axioms positive_bare_weight
end
end LQG.Canonical.ChangingSpinTree

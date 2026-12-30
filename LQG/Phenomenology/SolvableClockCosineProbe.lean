import LQG.Phenomenology.SolvableClockProbeClosure

/-! # Testing an unobserved spectral component with ordinary cosine waves
Differentiation is justified on the folded physical measure. It requires only
that the component is a weighted L² vector; no moments or smoothness of its
representative are required. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet Real Complex Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def sineTest (g:Spe)(s k:ℝ):ℂ:=(sineProbe s k:ℂ)*g k
def cosTest (g:Spe)(s k:ℝ):ℂ:=(Real.cos (s*k):ℂ)*g k

theorem finite_g (g:Spe):Integrable (g:ℝ→ℂ) physicalMeasure:=by
  letI:=measure_finite
  exact (Lp.memLp g).integrable (by norm_num)

theorem sine_test_int(g:Spe)(s:ℝ):Integrable (sineTest g s) physicalMeasure:=by
  apply ((finite_g g).norm.const_mul |s|).mono' _ _
  · exact ((show Measurable (fun k:ℝ=>(sineProbe s k:ℂ)) by unfold sineProbe;fun_prop).aestronglyMeasurable).mul (Lp.aestronglyMeasurable g)
  · apply Eventually.of_forall;intro k;rw [sineTest,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (probe_bound ..) (norm_nonneg _)

theorem test_k_d(g:Spe){k:ℝ}(hk:0<k)(s:ℝ):HasDerivAt (fun u=>sineTest g u k) (cosTest g s k) s:=by
  have H:=((((hasDerivAt_id s).mul_const k).sin.div_const k).ofReal_comp).mul_const (g k)
  apply H.congr_deriv;simp [cosTest,hk.ne']

theorem cos_test_d(g:Spe)(s:ℝ):HasDerivAt (fun u=>∫k,sineTest g u k ∂physicalMeasure) (∫k,cosTest g s k ∂physicalMeasure) s:=by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=sineTest g) (F':=cosTest g)
    (μ:=physicalMeasure) (bound:=fun k=>‖g k‖) (s:=univ) (x₀:=s) (by simp)
    (Eventually.of_forall fun t=>(sine_test_int g t).aestronglyMeasurable) (sine_test_int g s)
    (((show Continuous (fun k:ℝ=>(Real.cos (s*k):ℂ)) by fun_prop).aestronglyMeasurable).mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun k t _=>by
       rw [cosTest,norm_mul,Complex.norm_real,Real.norm_eq_abs];simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_cos_le_one _) (norm_nonneg (g k)))
    (finite_g g).norm (by filter_upwards [supported_positive] with k hk;exact fun t _=>test_k_d g hk t)).2

theorem perpendicular_cosine {g:Spe}(hg:g∈volumeSpanᗮ)(s:ℝ):(∫k,cosTest g s k ∂physicalMeasure)=0:=by
  have Z:(fun u=>∫k,sineTest g u k ∂physicalMeasure)=fun _=>0:=funext (perpendicular_sine hg)
  have D:=(cos_test_d g s).deriv;rw [Z,deriv_const] at D;exact D.symm

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.perpendicular_cosine

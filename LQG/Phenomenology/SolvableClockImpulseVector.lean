import LQG.Phenomenology.SolvableClockImpulseParseval

/-! # An actual weighted Hilbert-space wave packet saturates Bessel's inequality
The vector and all its coordinates are constructed in the spectral measure.
Normalization of Fourier modes is not substituted for completeness. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Poisson
open Real Complex Filter Set MeasureTheory Submodule
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
noncomputable section

private theorem wm:Measurable (fun k=>ENNReal.ofReal (firstWeight k)):=by unfold firstWeight;fun_prop
private theorem wt:∀ᵐ k ∂(volume.restrict (Ioi (0:ℝ))),ENNReal.ofReal (firstWeight k)<⊤:=Eventually.of_forall fun _=>ENNReal.ofReal_lt_top

theorem probe_mem(s:ℝ):MemLp (fun k=>(sineProbe s k:ℂ)) 2 physicalMeasure:=by
  apply (memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable;unfold sineProbe;fun_prop)).mpr
  rw [physicalMeasure,integrable_withDensity_iff wm wt]
  apply (probe_line_int s).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  simp only [ENNReal.toReal_ofReal (weight_pos hk).le,Complex.norm_real,Real.norm_eq_abs,sq_abs,probeLine];ring

def sineKet(s:ℝ):Spe:=(probe_mem s).toLp _

theorem sine_norm(s:ℝ):‖sineKet s‖^2=spectralMass s:=by
  rw [← @inner_self_eq_norm_sq ℂ]
  have H:inner ℂ (sineKet s) (sineKet s)=(spectralMass s:ℂ):=by
    rw [L2.inner_def,spectralMass,←integral_complex_ofReal]
    calc _=∫k:ℝ,(((sineProbe s k)^2:ℝ):ℂ) ∂physicalMeasure:=by
            apply integral_congr_ae;filter_upwards [(probe_mem s).coeFn_toLp] with k hk
            change inner ℂ (sineKet s k) (sineKet s k)=_
            rw [show sineKet s k=(sineProbe s k:ℂ) from hk,RCLike.inner_apply];push_cast;simp [sq]
         _=_:=by rw [weighted_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro k _;simp [probeLine]
  rw [H];rfl

theorem probe_row(s:ℝ)(j:ℕ):inner ℂ (eigenmode j) (sineKet s)=(responseSite j s:ℂ):=by
  rw [L2.inner_def,responseSite,sine_filtered,←integral_complex_ofReal]
  calc _=∫k,modal (statePoly j) k*(sineProbe s k:ℂ) ∂physicalMeasure:=by
          apply integral_congr_ae;filter_upwards [(probe_mem s).coeFn_toLp,(mode_mem j).coeFn_toLp] with k hk hmode
          rw [RCLike.inner_apply,show eigenmode j k=modal (statePoly j) k from hmode,show sineKet s k=(sineProbe s k:ℂ) from hk]
          unfold modal;simp [mul_comm]
       _=_:=by
          rw [weighted_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro k _
          simp only [modal,filteredSin,spectralSin,sineProbe,Complex.ofReal_div,Complex.ofReal_mul];ring

theorem saturated(s:ℝ):(∑'j:ℕ,‖inner ℂ (eigenmode j) (sineKet s)‖^2)=‖sineKet s‖^2:=by
  simp_rw [probe_row,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (impulse_parseval s).trans (sine_norm s).symm

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.saturated

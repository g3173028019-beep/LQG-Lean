import LQG.Phenomenology.SolvableClockWDWFluxPlancherel

/-! # Both separated Wheeler–DeWitt radiation profiles carry the full norm
The attractive factor of two one could infer by counting the two plane
waves at fixed volume is not present at either time end. Each branch alone
is an isometry from the physical Jacobi measure to the moving detector. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.SolvableProb LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Site Real Complex Set Filter MeasureTheory
open scoped FourierTransform ComplexConjugate ENNReal
noncomputable section

def signedData (past:Bool)(f:ℝ→ℂ):ℝ→ℂ:=if past then forwardData f else backwardData f

theorem branch_flux(past:Bool)(f:ℝ→ℂ){k:ℝ}(hk:0<k):
    (2*Real.pi)*‖signedData past f k‖^2=firstWeight k*‖f k‖^2:=by
  cases past <;> simp only [signedData,Bool.false_eq_true,↓reduceIte,forwardData,backwardData,norm_mul,norm_div,norm_neg,norm_I,norm_conj,
    Complex.norm_real,Real.norm_of_nonneg hk.le,Real.norm_of_nonneg Real.pi_pos.le,mul_one,mul_pow,div_pow,gamma_flux hk,firstWeight,Complex.norm_ofNat] <;>
    field_simp [Real.pi_ne_zero,(Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hk)).ne'] <;> ring

private theorem gammaSquare {f:ℝ→ℂ}(P:ResolvedInput f):
    Integrable (fun k:ℝ=>firstWeight k*‖f k‖^2) positiveAxis ∧
    (∫k,firstWeight k*‖f k‖^2 ∂positiveAxis)=‖P.physical.toLp f‖^2:=by
  have H:Integrable (fun k:ℝ=>‖f k‖^2) physicalMeasure:=(memLp_two_iff_integrable_sq_norm P.physical.aestronglyMeasurable).mp P.physical
  have m:Measurable (fun k:ℝ=>ENNReal.ofReal (firstWeight k)):=by unfold firstWeight;fun_prop
  have z:∀ᵐ k ∂positiveAxis,ENNReal.ofReal (firstWeight k)<⊤:=Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  constructor
  · rw [physicalMeasure,integrable_withDensity_iff m z] at H
    apply H.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [ENNReal.toReal_ofReal (Quadrature.weight_pos hk).le,mul_comm]
  · calc _=∫k,‖f k‖^2 ∂physicalMeasure:=by
           rw [physicalMeasure,integral_withDensity_eq_integral_toReal_smul m z];apply integral_congr_ae
           filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
           rw [ENNReal.toReal_ofReal (Quadrature.weight_pos hk).le];rfl
         _=∫k,‖P.physical.toLp f k‖^2 ∂physicalMeasure:=by
           apply integral_congr_ae;filter_upwards [P.physical.coeFn_toLp] with k hk;rw [hk]
         _=_:=hilbert_mass _

theorem whole_flux {f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):
    (∫t:ℝ,‖waveEnvelope (signedData past f) t‖^2)=‖P.physical.toLp f‖^2:=by
  let u:=signedData past f
  let h:ℝ→ℂ:=(Ioi 0).indicator u
  have U:Integrable u positiveAxis:=by cases past;exact (profile_int P).2;exact (profile_int P).1
  have H:Integrable h:=(integrable_indicator_iff measurableSet_Ioi).mpr U
  have UU:MemLp u 2 positiveAxis:=by
    apply (memLp_two_iff_integrable_sq_norm U.aestronglyMeasurable).mpr
    apply ((gammaSquare P).1.div_const (2*Real.pi)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    change firstWeight k*‖f k‖^2/(2*π)=‖signedData past f k‖^2
    rw [←branch_flux past f hk];field_simp [Real.pi_ne_zero]
  have HH:MemLp h 2 volume:=(memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr UU
  have E:(∫t:ℝ,‖waveEnvelope u t‖^2)=(2*π)*(∫k:ℝ,‖h k‖^2):=by
    rw [wave_as_fourier];simp_rw [linear_fourier]
    change (∫t:ℝ,‖𝓕 h (-t/(2*π))‖^2)=_
    calc _=∫t:ℝ,‖𝓕 h (t/(-2*π))‖^2:=by apply integral_congr_ae;exact Eventually.of_forall fun t=>by dsimp only;rw [show -t/(2*π)=t/(-2*π) by ring]
         _=(2*π)*(∫k:ℝ,‖𝓕 h k‖^2):=by
            rw [Measure.integral_comp_div (fun k:ℝ=>‖𝓕 h k‖^2),abs_of_neg (by linarith only [Real.pi_pos] : -2*π<0),smul_eq_mul];ring
         _=_:=by rw [ordinary_mass H HH]
  rw [E,←integral_const_mul,←(gammaSquare P).2,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae;apply Eventually.of_forall;intro k
  by_cases hk:k∈Ioi (0:ℝ)
  · simpa [h,u,hk] using branch_flux past f hk
  · simp [h,hk]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.whole_flux

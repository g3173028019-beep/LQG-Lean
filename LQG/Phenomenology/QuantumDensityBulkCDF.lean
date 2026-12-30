import LQG.Phenomenology.QuantumDensityPreparedMeasures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Sharp density-threshold probabilities of translated physical states
Weak convergence alone need not control a threshold discontinuity.
Prove that every threshold in the band has zero limiting atom, then
compute the CDF. At half critical density the two real phases predict
1/2±1/π rather than the same frequency. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open Real Complex Filter Set MeasureTheory
open scoped Topology InnerProductSpace Interval ENNReal
noncomputable section

theorem bulk_increasing:StrictMonoOn bulkEnergy (Icc (0:ℝ) π):=by
  intro a ha b hb hab;have h:=Real.strictAntiOn_cos ha hb hab;unfold bulkEnergy;linarith

theorem angle_preimage {t:ℝ}(ht:t∈Icc (0:ℝ) π):
    (bulkEnergy ⁻¹' Iic (bulkEnergy t))∩Ioc (0:ℝ) π=Ioc (0:ℝ) t:=by
  ext θ;constructor
  · rintro ⟨hm,hθ⟩;exact ⟨hθ.1,(bulk_increasing.le_iff_le ⟨hθ.1.le,hθ.2⟩ ht).mp hm⟩
  · rintro ⟨h0,h1⟩;exact ⟨bulk_increasing.monotoneOn ⟨h0.le,h1.trans ht.2⟩ ht h1,⟨h0,h1.trans ht.2⟩⟩

theorem no_threshold_atom {r t:ℝ}(hr:|r|≤1)(ht:t∈Icc (0:ℝ) π):
    (bulkProbability r hr:Measure ℝ) {bulkEnergy t}=0:=by
  change ((angleProbability r hr).map bulkEnergy:Measure ℝ) _=_
  rw [ProbabilityMeasure.map_apply' _ bulk_cont.measurable.aemeasurable (measurableSet_singleton _)]
  change angleMeasure r _=_
  rw [angle_mass hr _ (bulk_cont.measurable (measurableSet_singleton _))]
  have hnull:(volume:Measure ℝ) ((bulkEnergy ⁻¹' {bulkEnergy t})∩Ioc 0 π)=0:=by
    apply measure_mono_null _ (measure_singleton t);intro θ hθ;exact bulk_increasing.injOn ⟨hθ.2.1.le,hθ.2.2⟩ ht hθ.1
  rw [Measure.restrict_zero_set hnull,integral_zero_measure,ENNReal.ofReal_zero]

theorem angular_cdf {r t:ℝ}(hr:|r|≤1)(ht:t∈Icc (0:ℝ) π):
    (bulkProbability r hr:Measure ℝ).real (Iic (bulkEnergy t))=(t+r*Real.sin t)/π:=by
  have he:(∫θ in (0:ℝ)..t,angularWeight r θ)=(t+r*Real.sin t)/π:=by
    unfold angularWeight;rw [intervalIntegral.integral_div,intervalIntegral.integral_add intervalIntegrable_const (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const_mul,integral_cos];simp
  have hp:0≤∫θ in Ioc (0:ℝ) t,angularWeight r θ:=integral_nonneg (angular_nonnegative hr)
  rw [←he,intervalIntegral.integral_of_le ht.1]
  change (((angleProbability r hr).map bulkEnergy:Measure ℝ) (Iic (bulkEnergy t))).toReal=_
  rw [ProbabilityMeasure.map_apply' _ bulk_cont.measurable.aemeasurable measurableSet_Iic]
  change (angleMeasure r _).toReal=_
  rw [angle_mass hr _ (bulk_cont.measurable measurableSet_Iic),angle_preimage ht,ENNReal.toReal_ofReal hp]

theorem physical_threshold {z:ℂ}(hz:‖z‖=1){t:ℝ}(ht:t∈Icc (0:ℝ) π):
    Tendsto (fun n:ℕ=>(stateLaw (phasePair n z) (phase_pair_norm n hz):Measure ℝ).real (Iic (bulkEnergy t)))
      atTop (𝓝 ((t+z.re*Real.sin t)/π)):=by
  have hr:|z.re|≤1:=by simpa [hz] using Complex.abs_re_le_norm z
  let ν:=bulkProbability z.re hr
  have hν:(ν:Measure ℝ) (frontier (Iic (bulkEnergy t)))=0:=measure_mono_null (frontier_Iic_subset _) (no_threshold_atom hr ht)
  have h:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (prepared_measures_converge hz) hν
  have H:=(ENNReal.tendsto_toReal (measure_ne_top (ν:Measure ℝ) (Iic (bulkEnergy t)))).comp h
  rw [←angular_cdf hr ht];exact H

theorem density_cdf {z:ℂ}(hz:‖z‖=1){x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    Tendsto (fun n:ℕ=>(stateLaw (phasePair n z) (phase_pair_norm n hz):Measure ℝ).real (Iic x))
      atTop (𝓝 ((Real.arccos (1-2*x)+2*z.re*Real.sqrt (x*(1-x)))/π)):=by
  let t:=Real.arccos (1-2*x)
  have ht:t∈Icc (0:ℝ) π:=⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hc:bulkEnergy t=x:=by unfold bulkEnergy t;rw [Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1])];ring
  have hs:Real.sin t=2*Real.sqrt (x*(1-x)):=by
    unfold t;rw [Real.sin_arccos,show 1-(1-2*x)^2=4*(x*(1-x)) by ring,Real.sqrt_mul (by norm_num : 0≤(4:ℝ))];norm_num
  simpa only [hc,hs,show z.re*(2*Real.sqrt (x*(1-x)))=2*z.re*Real.sqrt (x*(1-x)) by ring] using physical_threshold hz ht

theorem half_density_prediction {z:ℂ}(hz:‖z‖=1):
    Tendsto (fun n:ℕ=>(stateLaw (phasePair n z) (phase_pair_norm n hz):Measure ℝ).real (Iic (1/2:ℝ)))
      atTop (𝓝 (1/2+z.re/π)):=by
  have h:=physical_threshold hz (t:=π/2) ⟨by positivity,by linarith [pi_pos]⟩
  rw [show bulkEnergy (π/2)=1/2 by simp [bulkEnergy],Real.sin_pi_div_two,mul_one,
      show (π/2+z.re)/π=1/2+z.re/π by field_simp [pi_ne_zero] ] at h
  exact h

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.density_cdf
#print axioms LQG.Phenomenology.DensityVolume.half_density_prediction

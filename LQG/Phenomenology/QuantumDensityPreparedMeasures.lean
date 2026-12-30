import LQG.Phenomenology.QuantumDensityPhaseAngle
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Born measures for actual preparations and their large-volume pushforward
The physical state induces a Riesz measure through its expectation of
the spectral calculus. The limiting measure is constructed independently
by pushing an explicit positive angular density to x=ρ/ρc. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open Real Complex Filter Set MeasureTheory CompactlySupportedContinuousMap
open scoped Topology InnerProductSpace Interval CompactlySupported ENNReal
noncomputable section

def stateFunctional (u:Hilb):C_c(SpectralPoints,ℝ)→ₚ[ℝ]ℝ:=PositiveLinearMap.mk₀
  {toFun:=fun f=>(inner ℂ u (calculus f.toContinuousMap u)).re
   map_add':=by
      intro a b
      change (inner ℂ u (calculus (a.toContinuousMap+b.toContinuousMap) u)).re=_
      rw [map_add];change (inner ℂ u (calculus a.toContinuousMap u+calculus b.toContinuousMap u)).re=_;rw [inner_add_right,Complex.add_re]
   map_smul':=by
      intro r a
      change (inner ℂ u (calculus (r • a.toContinuousMap) u)).re=r*(inner ℂ u (calculus a.toContinuousMap u)).re
      rw [map_smul];change (inner ℂ u (r • calculus a.toContinuousMap u)).re=_
      rw [←Complex.coe_smul,inner_smul_right];simp}
  (by intro f hf
      have hp:0≤calculus f.toContinuousMap:=(cfcHom_nonneg_iff density_selfadjoint).mpr hf
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_right _)

def rieszState (u:Hilb):Measure SpectralPoints:=RealRMK.rieszMeasure (stateFunctional u)
theorem state_eval (u:Hilb)(f:C(SpectralPoints,ℝ)):(∫s,f s ∂rieszState u)=(inner ℂ u (calculus f u)).re:=
  RealRMK.integral_rieszMeasure (stateFunctional u) (continuousMapEquiv f)
instance stateFinite (u:Hilb):IsFiniteMeasure (rieszState u):=by unfold rieszState;infer_instance

def spectralState (u:Hilb)(hu:‖u‖=1):ProbabilityMeasure SpectralPoints:=
  ⟨rieszState u,by
    apply isProbabilityMeasure_iff_real.mpr
    have h:=state_eval u 1
    change (∫s:SpectralPoints,(1:ℝ) ∂rieszState u)=(inner ℂ u (calculus 1 u)).re at h
    rw [map_one] at h
    have hh:(inner ℂ u u).re=‖u‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) _
    simpa [Measure.real,hh,hu] using h⟩

def stateLaw (u:Hilb)(hu:‖u‖=1):ProbabilityMeasure ℝ:=(spectralState u hu).map Subtype.val

theorem state_law (u:Hilb)(hu:‖u‖=1)(f:C(ℝ,ℝ)):(∫x,f x ∂(stateLaw u hu:Measure ℝ))=(inner ℂ u (transfer f u)).re:=by
  change (∫x,f x ∂(rieszState u).map Subtype.val)=_
  rw [integral_map measurable_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable]
  exact state_eval u (f.restrict _)

def angleMeasure (r:ℝ):Measure ℝ:=(volume.restrict (Ioc (0:ℝ) π)).withDensity (fun θ=>ENNReal.ofReal (angularWeight r θ))

theorem weight_cont (r:ℝ):Continuous (angularWeight r):=by unfold angularWeight;fun_prop

theorem angle_mass {r:ℝ}(hr:|r|≤1)(A:Set ℝ)(hA:MeasurableSet A):
    angleMeasure r A=ENNReal.ofReal (∫θ in A∩Ioc (0:ℝ) π,angularWeight r θ):=by
  rw [angleMeasure,withDensity_apply _ hA,Measure.restrict_restrict hA,ofReal_integral_eq_lintegral_ofReal]
  · exact (weight_cont r).integrableOn_Icc.mono_set (fun θ h=>⟨h.2.1.le,h.2.2⟩)
  · exact Eventually.of_forall (angular_nonnegative hr)

def angleProbability (r:ℝ)(hr:|r|≤1):ProbabilityMeasure ℝ:=
  ⟨angleMeasure r,⟨by
    rw [angle_mass hr univ MeasurableSet.univ,univ_inter]
    have h:=angular_normalization r;unfold angularRead at h
    rw [intervalIntegral.integral_of_le pi_pos.le] at h
    simp [show (∫θ in Ioc (0:ℝ) π,angularWeight r θ)=1 by simpa using h]⟩⟩

def bulkProbability (r:ℝ)(hr:|r|≤1):ProbabilityMeasure ℝ:=(angleProbability r hr).map bulkEnergy

theorem bulk_cont:Continuous bulkEnergy:=by unfold bulkEnergy;fun_prop
theorem observed_limit_law {r:ℝ}(hr:|r|≤1)(f:C(ℝ,ℝ)):
    (∫x,f x ∂(bulkProbability r hr:Measure ℝ))=angularRead r f:=by
  change (∫x,f x ∂(angleMeasure r).map bulkEnergy)=_
  rw [integral_map bulk_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable,angleMeasure,
      integral_withDensity_eq_integral_toReal_smul₀ (μ:=volume.restrict (Ioc (0:ℝ) π)) (f:=fun θ:ℝ=>ENNReal.ofReal (angularWeight r θ)) ((ENNReal.measurable_ofReal.comp (weight_cont r).measurable).aemeasurable) (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) (fun θ:ℝ=>f (bulkEnergy θ)),
      angularRead,intervalIntegral.integral_of_le pi_pos.le]
  apply integral_congr_ae;filter_upwards [] with θ;rw [ENNReal.toReal_ofReal (angular_nonnegative hr θ),smul_eq_mul,mul_comm]

theorem prepared_measures_converge {z:ℂ}(hz:‖z‖=1):
    Tendsto (fun n:ℕ=>stateLaw (phasePair n z) (phase_pair_norm n hz)) atTop
        (𝓝 (bulkProbability z.re (by simpa [hz] using Complex.abs_re_le_norm z))):=by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr;intro f
  have h:=phase_read_bulk hz f.toContinuousMap
  change Tendsto _ atTop (𝓝 (∫x,f.toContinuousMap x ∂(bulkProbability z.re _:Measure ℝ)))
  rw [observed_limit_law]
  apply h.congr';filter_upwards [] with n
  exact (state_law _ _ f.toContinuousMap).symm

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.prepared_measures_converge

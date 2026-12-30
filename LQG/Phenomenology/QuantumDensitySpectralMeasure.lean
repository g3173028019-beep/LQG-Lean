import LQG.Phenomenology.QuantumDensityCyclic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The actual scalar spectral probability measure
Continuous real functions of the positive-volume sLQC density D are
evaluated in the normalized vector e₀. Riesz–Markov supplies an actual
probability measure on σ(D), not an independently posited distribution.
Cyclicity (proved separately) makes this the maximal spectral type. -/
namespace LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.QuantumDensity
open Real Complex Filter Set MeasureTheory CompactlySupportedContinuousMap
open scoped Topology InnerProductSpace CompactlySupported ENNReal
noncomputable section

abbrev SpectralPoints:=↥(spectrum ℝ dimensionlessDensity)
abbrev AlgebraD:=Hilb→L[ℂ]Hilb

theorem density_selfadjoint:IsSelfAdjoint dimensionlessDensity:=
  (ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp).isSelfAdjoint

def calculus:C(SpectralPoints,ℝ)→⋆ₐ[ℝ]AlgebraD:=cfcHom density_selfadjoint

theorem eye_inner (f:Hilb):inner ℂ (eye 0) f=f 0:=by
  rw [eye,lp.inner_single_left,RCLike.inner_apply'];simp

def siteFunctional:C_c(SpectralPoints,ℝ)→ₚ[ℝ]ℝ:=PositiveLinearMap.mk₀
  {toFun:=fun f=>(calculus f.toContinuousMap (eye 0) 0).re
   map_add':=by
     intro f g
     change ((calculus (f.toContinuousMap+g.toContinuousMap)) (eye 0) 0).re=_
     rw [map_add];rfl
   map_smul':=by
     intro r f
     change (calculus (r • f.toContinuousMap) (eye 0) 0).re=r*(calculus f.toContinuousMap (eye 0) 0).re
     rw [map_smul];change (r • (calculus f.toContinuousMap (eye 0) 0)).re=_;simp}
  (by intro f hf
      have hp:0≤calculus f.toContinuousMap:=(cfcHom_nonneg_iff density_selfadjoint).mpr hf
      have hh:=(ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_right (eye 0)
      rw [eye_inner] at hh;exact hh)

def measure:Measure SpectralPoints:=RealRMK.rieszMeasure siteFunctional

theorem law_continuous (f:C(SpectralPoints,ℝ)):(∫s,f s ∂measure)=(calculus f (eye 0) 0).re:=
  RealRMK.integral_rieszMeasure siteFunctional (continuousMapEquiv f)

instance measure_finite:IsFiniteMeasure measure:=by unfold measure;infer_instance

theorem probability:IsProbabilityMeasure measure:=by
  apply isProbabilityMeasure_iff_real.mpr
  have h:=law_continuous (1:C(SpectralPoints,ℝ))
  change (∫ _,(1:ℝ) ∂measure)=(calculus 1 (eye 0) 0).re at h
  simpa [map_one,eye,Measure.real] using h

theorem calculus_id:calculus ((ContinuousMap.id ℝ).restrict (spectrum ℝ dimensionlessDensity))=dimensionlessDensity:=
  cfcHom_id density_selfadjoint

theorem spectral_interval:∀s:SpectralPoints,(0:ℝ)≤(s:ℝ) ∧ (s:ℝ)≤1:=by
  rintro ⟨r,hr⟩;rw [full_real_spectrum] at hr;exact hr

end
end LQG.Phenomenology.DensityMeasure
#print axioms LQG.Phenomenology.DensityMeasure.probability

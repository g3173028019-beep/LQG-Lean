import LQG.Phenomenology.QuantumDensityEndpointPolys
import LQG.Phenomenology.QuantumDensityBorelLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Density measurement in every physical volume eigenstate
The measure just constructed acts also on arbitrary continuous observables:
the real-space profile of |ν=4λ(n+1)⟩ is exactly Pₙ² times the first-site
law. The stronger off-diagonal identity measures volume coherences. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.DensityFlux LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
noncomputable section

theorem measure_on_line (f:C(ℝ,ℝ)):
    (∫s:SpectralPoints,f (s:ℝ) ∂measure) = ∫x:ℝ,f x*profile x:=by
  have hm:(∫x:ℝ,f x ∂densityLaw)=∫s:SpectralPoints,f (s:ℝ) ∂measure:=by
    unfold densityLaw;rw [integral_map measurable_subtypeVal.aemeasurable f.continuous.aestronglyMeasurable]
  rw [←hm,densityLaw_eq_withDensity,weighted]
  have hf:Measurable (fun x:ℝ=>ENNReal.ofReal (profile x)):=ENNReal.measurable_ofReal.comp profile_continuous.measurable
  have h:=integral_withDensity_eq_integral_toReal_smul₀ (μ:=(volume:Measure ℝ)) hf.aemeasurable (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) (fun x:ℝ=>f x)
  refine h.trans ?_
  apply integral_congr_ae;filter_upwards [] with x;rw [ENNReal.toReal_ofReal (profile_nonnegative _),smul_eq_mul,mul_comm]

theorem real_volume_amplitude (j k:ℕ)(f:C(ℝ,ℝ)):
    (inner ℂ (eye j) (transfer f (eye k))).im=0:=by
  have hs (u v:Hilb):inner ℂ (transfer (poly j) u) v=inner ℂ u (transfer (poly j) v):=trans_symmetric (poly j) _ _
  rw [←site_preparation j,←site_preparation k,hs,eye_test]
  have H:=real_entry ((poly j*f*poly k).restrict (spectrum ℝ dimensionlessDensity))
  change (transfer (poly j*f*poly k) (eye 0) 0).im=0 at H
  rw [map_mul,map_mul] at H;exact H

theorem measured_volume_amplitude (j k:ℕ)(f:C(ℝ,ℝ)):
    inner ℂ (eye j) (transfer f (eye k))=
      ((∫x:ℝ,poly j x*f x*poly k x*profile x):ℝ):=by
  apply Complex.ext
  · exact (bilinear_spectral j k f).trans (measure_on_line (poly j*f*poly k))
  · exact real_volume_amplitude j k f

def siteProfile (j:ℕ)(x:ℝ):ℝ:=(poly j x)^2*profile x

theorem measured_site (j:ℕ)(f:C(ℝ,ℝ)):(transfer f (eye j) j).re=∫x:ℝ,f x*siteProfile j x:=by
  rw [←eye_test];have h:=congrArg Complex.re (measured_volume_amplitude j j f);rw [Complex.ofReal_re] at h;rw [h]
  apply integral_congr_ae;filter_upwards [] with x;unfold siteProfile;ring

theorem site_normalized (j:ℕ):(∫x:ℝ,siteProfile j x)=1:=by
  simpa [eye] using (measured_site j 1).symm

theorem site_profile_inside {x:ℝ}(hx:0<x)(h1:x<1)(j:ℕ):siteProfile j x=siteShape j x:=by
  simp only [siteProfile,siteShape,profile_inside hx h1]

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.measured_volume_amplitude
#print axioms LQG.Phenomenology.DensityVolume.site_normalized

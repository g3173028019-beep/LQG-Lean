import LQG.SpinFoam.PortCartanHaar
import LQG.SpinFoam.BoostRadialReturn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive-chamber pushforward of genuine Lorentz Haar. Integration against
complex radial amplitudes, not only their positive envelopes. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Real Filter LightlikePort
open scoped ENNReal
noncomputable section

def groupRapidity(G:Frame):ℝ:=arcosh (coshDist G)
def radialJac(R:ℝ):ℝ≥0∞:=ENNReal.ofReal (4*π^3)*ENNReal.ofReal (sinh R^2)
def radialHaar:Measure ℝ:=(volume.restrict (Ioi (0:ℝ))).withDensity radialJac

theorem measurable_rapidity : Measurable groupRapidity:=by
  have a:Measurable arcosh:=by unfold arcosh;fun_prop
  exact a.comp continuous_coshDist.measurable
theorem measurable_radialJac:Measurable radialJac:=by unfold radialJac;fun_prop

theorem radial_positive_integral (F:ℝ→ℝ≥0∞)(f:Measurable F):
    (∫⁻G:Frame,F (groupRapidity G) ∂haarC)=∫⁻r,F r ∂radialHaar:=by
  have a:Measurable arcosh:=by unfold arcosh;fun_prop
  let A:=fun t=>F (arcosh t)
  change (∫⁻G:Frame,A (coshDist G) ∂haarC)=_
  rw [lintegral_coshDist_sinh (Φ:=A) (f.comp a),radialHaar,lintegral_withDensity_eq_lintegral_mul _ measurable_radialJac f]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi;intro r hr
  dsimp [A,radialJac];rw [arcosh_cosh (le_of_lt hr),mul_assoc]

theorem radial_pushforward:Measure.map groupRapidity haarC=radialHaar:=by
  ext S hs
  have sm:Measurable (S.indicator (1:ℝ→ℝ≥0∞)):=measurable_one.indicator hs
  rw [←lintegral_indicator_one hs,←lintegral_indicator_one (μ:=radialHaar) hs,lintegral_map sm measurable_rapidity]
  exact radial_positive_integral _ sm

theorem complex_haar_radial (F:ℝ→ℂ)(f:Measurable F):
  (∫G:Frame,F (groupRapidity G) ∂haarC)=
       (4*π^3:ℝ) • (∫R in Ioi (0:ℝ),(sinh R^2:ℝ) • F R):=by
  rw [←integral_map measurable_rapidity.aemeasurable f.aestronglyMeasurable,radial_pushforward,radialHaar,
    integral_withDensity_eq_integral_toReal_smul measurable_radialJac
      (Eventually.of_forall fun R=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [radialJac,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤4*π^3),
     ENNReal.toReal_ofReal (sq_nonneg _),mul_smul,integral_smul]

#print axioms radial_pushforward
#print axioms complex_haar_radial
end
end LQG.SpinFoam.Magnetic

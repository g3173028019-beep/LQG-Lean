import LQG.Continuum.LorentzGlobalKernel
import LQG.SpinFoam.PortCartanHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Cubing the uniform compressed Lorentz envelope crosses the genuine Haar
integrability threshold. Haar is on all SL(2,C), not just a Cartan ray. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.LightlikePort
def radialCapE (u:ℝ):ℝ≥0∞:=ENNReal.ofReal (polarEnvelope u)
theorem radialCap_meas:Measurable radialCapE:=by unfold radialCapE polarEnvelope;fun_prop
theorem cubic_majorant:
    (∫⁻g, (radialCapE (coshDist g))^3 ∂haarC)<⊤:=by
  rw [lintegral_coshDist (Φ:=fun u=>radialCapE u^3) (radialCap_meas.pow_const 3)]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have F:=((integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ)< -1) (by norm_num:(0:ℝ)<1)).const_mul ((32:ℝ)^3)).hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) F
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  have U:1<u:=hu;have up:0<u:=by linarith
  have a:0≤polarEnvelope u:=le_min (by norm_num) (div_nonneg (by norm_num) (by linarith))
  have b:polarEnvelope u≤32/u:=by
    apply (min_le_right _ _).trans
    apply div_le_div_of_nonneg_left (by norm_num) up;linarith
  have k:√(u^2-1)≤u:= (Real.sqrt_le_iff).mpr ⟨up.le,by linarith⟩
  change ENNReal.ofReal _*ENNReal.ofReal (polarEnvelope u)^3≤‖(32:ℝ)^3*u^(-2:ℝ)‖ₑ
  rw [← ENNReal.ofReal_pow a,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),Real.eNorm_eq_ofReal_abs,abs_of_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc _≤u*(32/u)^3:=by gcongr
       _=32^3*u^(-2:ℝ):=by rw [Real.rpow_neg up.le];norm_num;field_simp [up.ne'];norm_num
#print axioms cubic_majorant
end LQG.Continuum.BoostRadial

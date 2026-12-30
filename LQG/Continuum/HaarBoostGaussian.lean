import LQG.Continuum.AllBoostVolume
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! Exact three-dimensional Haar small-boost upper estimate. The compact
SU(2) directions are not discarded; the SL(2,C) push-forward is the full
4π³√(u²−1)du measure. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace LQG.Continuum.CubeStar
open LQG.SpinFoam.LightlikePort
def nearExp (b u:ℝ):ℝ≥0∞:=if u ≤ 2 then ENNReal.ofReal (exp (-(b*(u-1)))) else 0
theorem sqrt_laplace {b:ℝ}(hb:0<b):
 (∫⁻s in Ioi (0:ℝ),ENNReal.ofReal (sqrt s*exp (-(b*s))))=
 ENNReal.ofReal ((1/b)^(3/2:ℝ)*Gamma (3/2)):=by
  let f(s:ℝ):=s^((3/2:ℝ)-1)*exp (-(b*s))
  have hf:IntegrableOn f (Ioi 0):=by
    simpa only [f,Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=((3/2:ℝ)-1)) (b:=b) (by norm_num) (by norm_num) hb)
  have F:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),0 ≤ f s:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (exp_pos _).le
  calc _=∫⁻s in Ioi (0:ℝ),ENNReal.ofReal (f s):=by
          apply setLIntegral_congr_fun measurableSet_Ioi;intro s _
          change ENNReal.ofReal (sqrt s*exp (-(b*s)))=ENNReal.ofReal (f s)
          rw [sqrt_eq_rpow];norm_num [f]
       _=_:=by rw [←ofReal_integral_eq_lintegral_ofReal hf F];congr 1;exact integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hb
theorem compact_gaussian {b:ℝ}(hb:0<b):
 (∫⁻G,nearExp b (coshDist G) ∂haarC) ≤ 
 ENNReal.ofReal (4*π^3)*(2*ENNReal.ofReal ((1/b)^(3/2:ℝ)*Gamma (3/2))):=by
  have hm:Measurable (nearExp b):=by unfold nearExp;exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
  rw [lintegral_coshDist hm]
  apply mul_le_mul' le_rfl
  calc _ ≤ ∫⁻u in Ioi (1:ℝ),(2:ℝ≥0∞)*ENNReal.ofReal (sqrt (u-1)*exp (-(b*(u-1)))):=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
          have U:1<u:=hu
          by_cases h:u ≤ 2
          · rw [nearExp,if_pos h,←ENNReal.ofReal_mul (sqrt_nonneg _),←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num:0 ≤ (2:ℝ))]
            apply ENNReal.ofReal_le_ofReal
            have S:sqrt (u^2-1) ≤ 2*sqrt (u-1):=by
              calc _ ≤ sqrt (4*(u-1)):=sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr U.le) (show 0 ≤ 3-u by linarith)])
                   _=_:=by rw [sqrt_mul (by norm_num:0 ≤ (4:ℝ))];norm_num
            nlinarith [mul_le_mul_of_nonneg_right S (exp_pos (-(b*(u-1)))).le]
          · simp [nearExp,h]
       _=_:=by
         rw [lintegral_const_mul' _ _ (by norm_num),lintegral_Ioi_affine (α:=(1:ℝ)) (by norm_num) (1:ℝ)]
         simp only [ENNReal.ofReal_one,one_mul,add_sub_cancel_right]
         rw [sqrt_laplace hb]
#print axioms compact_gaussian
end LQG.Continuum.CubeStar

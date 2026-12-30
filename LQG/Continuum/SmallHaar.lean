import LQG.Continuum.MatrixDistribution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Explicit normalized Haar mass near the SU(2) identity from the
matrix Weyl law. A continuous compact angular tent is enough; no
small-ball scaling or group-dimension assumption is postulated. -/
noncomputable section
open Real MeasureTheory Filter Set
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph MatrixClass
def hat (r x:ℝ):ℝ:=max 0 (1-arccos x/r)
def probe (r:ℝ) (g:SU2):ℝ:=hat r (su2HalfTr g)
theorem hat_cont (r:ℝ):Continuous (hat r):=continuous_const.max (continuous_const.sub (continuous_arccos.div_const _))
theorem probe_cont (r:ℝ):Continuous (probe r):=(hat_cont r).comp continuous_su2HalfTr
theorem probe_bounds {r:ℝ} (hr:0<r) (g:SU2) : 0 ≤ probe r g ∧ probe r g ≤ 1:=by
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
  have h:=div_nonneg (arccos_nonneg (su2HalfTr g)) hr.le
  linarith

theorem haar_box_lower {r:ℝ} (hr:0<r) (hb:r ≤ 1):
    r^3/(6*Real.pi^3) ≤ ∫ g:SU2,probe r g ∂H:=by
  rw [show (∫ g:SU2,probe r g ∂H)=_ from canonical_half_circle (hat r) (hat_cont r)]
  let f:=fun u:ℝ=>hat r (cos u)*sin u^2
  have hf:Continuous f:=((hat_cont r).comp continuous_cos).mul (continuous_sin.pow 2)
  have hpi:=pi_pos
  have hsmall:0 ≤ r/2:=by linarith
  have hmax:r/2 ≤ Real.pi:=by linarith [Real.pi_gt_three]
  have hcmp: (∫ u in (0:ℝ)..r/2,(2/Real.pi^2)*u^2) ≤ ∫u in (0:ℝ)..r/2,f u:=by
    apply intervalIntegral.integral_mono_on hsmall ((by fun_prop : Continuous (fun u:ℝ=>(2/Real.pi^2)*u^2)).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro u hu
    have hc:arccos (cos u)=u:=arccos_cos hu.1 (hu.2.trans hmax)
    have hv:(1:ℝ)/2 ≤ hat r (cos u):=by
      apply le_trans _ (le_max_right _ _)
      rw [hc]
      have h:= (div_le_iff₀ hr).2 (show u ≤ (1/2)*r by linarith [hu.2]);linarith
    have hl:=mul_le_sin hu.1 (by linarith [hu.2,pi_gt_three])
    have hs:0 ≤ 2/Real.pi*u:=mul_nonneg (by positivity) hu.1
    have hsq:=pow_le_pow_left₀ hs hl 2
    calc 2/Real.pi^2*u^2 = (1/2)*(2/Real.pi*u)^2 :=by ring
         _ ≤ hat r (cos u)*sin u^2:=mul_le_mul hv hsq (sq_nonneg _) ((by linarith): 0 ≤ hat r (cos u))
  have hbig:(∫ u in (0:ℝ)..r/2,f u) ≤ ∫ u in (0:ℝ)..Real.pi,f u:=
    intervalIntegral.integral_mono_interval le_rfl hsmall hmax
      (Eventually.of_forall fun u=>mul_nonneg (le_max_left _ _) (sq_nonneg _)) (hf.intervalIntegrable _ _)
  have hval:(∫ u in (0:ℝ)..r/2,(2/Real.pi^2)*u^2)=r^3/(12*Real.pi^2):=by
    rw [intervalIntegral.integral_const_mul,integral_pow];norm_num;ring
  calc r^3/(6*Real.pi^3) = (2/Real.pi)*(∫ u in (0:ℝ)..r/2,(2/Real.pi^2)*u^2):=by rw [hval];field_simp;ring
       _ ≤ (2/Real.pi)*(∫ u in (0:ℝ)..Real.pi,f u):=mul_le_mul_of_nonneg_left (hcmp.trans hbig) (by positivity)

#print axioms haar_box_lower
end LQG.Continuum.Sheet

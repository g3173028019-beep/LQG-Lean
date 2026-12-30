import LQG.SpinFoam.PortCartanDecomp
import LQG.SpinFoam.RepairGreenSphericalSourceLimit
import LQG.SpinFoam.RepairCompactChartRadialLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace LQG.SpinFoam.LightlikePort
open Matrix Complex Real
noncomputable section
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

private theorem row0 (U : SU2compact) :
    normSq (U.val 0 0) + normSq (U.val 0 1) = 1 := by
  have h := congrArg (fun M : M2 => (M 0 0).re) (SU2_mul_star U)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_re,
    Complex.normSq_apply, pow_two] using h

private theorem row1 (U : SU2compact) :
    normSq (U.val 1 0) + normSq (U.val 1 1) = 1 := by
  have h := congrArg (fun M : M2 => (M 1 1).re) (SU2_mul_star U)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_re,
    Complex.normSq_apply, pow_two] using h

private theorem col0 (U : SU2compact) :
    normSq (U.val 0 0) + normSq (U.val 1 0) = 1 := by
  have h := congrArg (fun M : M2 => (M 0 0).re) (SU2_star_mul U)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_re,
    Complex.normSq_apply, pow_two] using h

/-- Exact H³ radial law of cosines for the original SL(2,C) Cartan carriers,
with the actual compact SU(2) entry as angular coordinate. -/
theorem green_angular_distance (r s : ℝ) (U : SU2compact) :
    coshDist (diagR r * SL2C.ofSU2 U * diagR s) =
    Real.cosh r * Real.cosh s + (2 * normSq (U.val 0 0) - 1) * Real.sinh r * Real.sinh s := by
  have h01 : normSq (U.val 0 1) = 1 - normSq (U.val 0 0) := by linarith [row0 U]
  have h10 : normSq (U.val 1 0) = 1 - normSq (U.val 0 0) := by linarith [col0 U]
  have h11 : normSq (U.val 1 1) = normSq (U.val 0 0) := by linarith [row1 U]
  simp only [coshDist, Matrix.SpecialLinearGroup.coe_mul, SL2C.coe_ofSU2,
    coe_diagR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add,
    Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [h01, h10, h11]
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
  have h (x : ℝ) : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hn (x : ℝ) : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h r, h s, hn r, hn s]
  ring


open MeasureTheory Set
open LQG.Kinematics.Graph LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam.Magnetic

/-- Haar average of the true Green kernel after two physical radial boosts. -/
theorem green_angular_haar_average (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∫ U : SU2compact, green (Real.arcosh (coshDist (diagR r * SL2C.ofSU2 U * diagR s))) ∂H) =
      green (max r s) := by
  let F : ℝ → ℝ := fun q => green (Real.arcosh q)
  let c : ℝ := -2 * Real.sinh r * Real.sinh s
  let d : ℝ := Real.cosh (r+s)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.sinh_pos_iff.mpr hr).ne') (Real.sinh_pos_iff.mpr hs).ne'
  have hm : Measurable F := by unfold F green Real.arcosh; fun_prop
  have hmap : (∫ U : SU2compact, F (c * hopfSecond U + d) ∂H) =
      ∫ x in (0:ℝ)..1, F (c*x+d) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h := integral_map (μ:=H) hopfSecond_cont.measurable.aemeasurable
      (f := fun x : ℝ => F (c*x+d)) (hm.comp (by fun_prop)).aestronglyMeasurable
    rw [hopfSecond_uniform, uniform01] at h
    exact h.symm
  have hstart : c*0+d = Real.cosh (r+s) := by simp [d]
  have hend : c*1+d = Real.cosh |r-s| := by
    rw [Real.cosh_abs, Real.cosh_sub]
    simp only [c, d, Real.cosh_add, mul_one]
    ring
  have hcv : (∫ u in |r-s|..(r+s), green u * Real.sinh u) =
      ∫ q in (Real.cosh |r-s|)..(Real.cosh (r+s)), F q := by
    have hh : |r-s| ≤ r+s := abs_le.mpr (by constructor <;> linarith)
    have ht := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a:=|r-s|) (b:=r+s) (f:=Real.cosh) (f':=Real.sinh) (g:=F)
      Real.continuous_cosh.continuousOn (fun x _ => Real.hasDerivAt_cosh x)
      (fun x hx => Real.sinh_nonneg_iff.mpr (by
        rw [min_eq_left hh] at hx
        exact abs_nonneg (r-s) |>.trans hx.1.le))
    rw [← ht]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hh] at hx
    simp only [Function.comp_apply, F, Real.arcosh_cosh ((abs_nonneg (r-s)).trans hx.1)]
  calc
    _ = ∫ U : SU2compact, F (c * hopfSecond U + d) ∂H := by
      apply integral_congr_ae
      filter_upwards [] with U
      change F (coshDist (diagR r * SL2C.ofSU2 U * diagR s)) = _
      congr 1
      rw [green_angular_distance]
      have hcol := col0 U
      unfold c d hopfSecond
      rw [Real.cosh_add]
      linear_combination (2 * Real.sinh r * Real.sinh s) * hcol
    _ = ∫ x in (0:ℝ)..1, F (c*x+d) := hmap
    _ = c⁻¹ • ∫ q in (c*0+d)..(c*1+d), F q :=
      intervalIntegral.integral_comp_mul_add F hc d
    _ = sphericalGreenAverage r s := by
      rw [hstart, hend, intervalIntegral.integral_symm, ← hcv]
      unfold sphericalGreenAverage c
      rw [smul_eq_mul]
      ring
    _ = green (max r s) := spherical_green_average r s hr hs

#print axioms green_angular_distance
#print axioms green_angular_haar_average
end
end LQG.SpinFoam.LightlikePort

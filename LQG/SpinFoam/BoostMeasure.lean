import LQG.SpinFoam.ChartIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact CP¹ scalar-density integral as a function of the relative boost.
The radial calculation precedes its identification with a diagonal SL(2,C)
pair. This separates a genuine decay estimate from the crude distortion bound. -/
namespace LQG.SpinFoam
open MeasureTheory MeasureTheory.Measure Set Filter Real
open scoped Topology
noncomputable section

theorem complex_normSq_radial (f : ℝ → ℝ) :
    (∫ u : ℂ, f (‖u‖^2)) = π * ∫ t in Ioi (0:ℝ), f t := by
  have sub : (∫ t in Ioi (0:ℝ), (2*t)*f (t^2)) = ∫ t in Ioi (0:ℝ), f t := by
    simpa [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_two,smul_eq_mul] using
      (integral_comp_rpow_Ioi_of_pos (g := f) (show (0:ℝ)<2 by norm_num))
  calc
    _ = ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-π) π, x.1 * f (|x.1|^2) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp only [Complex.norm_polarCoord_symm,smul_eq_mul]
    _ = (∫ t in Ioi (0:ℝ), t * f (t^2)) * ∫ _ in Ioo (-π) π, (1:ℝ) := by
      rw [← setIntegral_prod_mul,volume_eq_prod]
      simp [sq_abs]
    _ = (2*π) * ∫ t in Ioi (0:ℝ), t * f (t^2) := by
      rw [integral_const,measureReal_restrict_apply MeasurableSet.univ]
      simp [volume_real_Ioo_of_le (show -π ≤ π by linarith [pi_pos])]
      ring
    _ = _ := by
      rw [← sub]
      simp_rw [mul_assoc (2:ℝ), integral_const_mul]
      ring

/-- Positive unequal parameters; the equality case is handled separately,
rather than extending a 0/0 quotient by Lean's default field division. -/
theorem radial_Mobius_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a ≠ b) :
    (∫ t in Ioi (0:ℝ), ((1+t)*(a+b*t))⁻¹) = Real.log (a/b)/(a-b) := by
  let F := fun t : ℝ => (Real.log (1+t) - Real.log (a+b*t))/(a-b)
  have deriv (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt F (((1+t)*(a+b*t))⁻¹) t := by
    have ht' : (0:ℝ) ≤ t := ht
    have h₁ : 0 < 1+t := by positivity
    have h₂ : 0 < a+b*t := by positivity
    have d₁ := (Real.hasDerivAt_log h₁.ne').comp t ((hasDerivAt_id t).const_add 1)
    have d₂ := (Real.hasDerivAt_log h₂.ne').comp t (((hasDerivAt_id t).const_mul b).const_add a)
    convert ((d₁.sub d₂).div_const (a-b)) using 1
    · rfl
    · field_simp [h₁.ne',h₂.ne',sub_ne_zero.mpr hab]
      ring
  have den : Tendsto (fun t:ℝ=> a+b*t) atTop atTop :=
    tendsto_atTop_add_const_left atTop a (tendsto_id.const_mul_atTop hb)
  have limRat : Tendsto (fun t:ℝ=>(1+t)/(a+b*t)) atTop (𝓝 b⁻¹) := by
    have h := (den.const_mul_atTop hb).const_div_atTop (b-a)
    have h' : Tendsto (fun t:ℝ=>b⁻¹+(b-a)/(b*(a+b*t))) atTop (𝓝 b⁻¹) := by
      simpa using (tendsto_const_nhds (x := b⁻¹)).add h
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hd : a+b*t ≠ 0 := by positivity
    field_simp [hb.ne',hd]
    ring
  have hlim : Tendsto F atTop (𝓝 (Real.log b⁻¹/(a-b))) := by
    apply ((Real.continuousAt_log (inv_ne_zero hb.ne')).tendsto.comp limRat).div_const (a-b) |>.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold F
    simp only [Function.comp_apply]
    rw [Real.log_div (by positivity) (by positivity)]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' deriv
    (fun t (ht : 0<t) => by positivity) hlim]
  simp only [F,add_zero,mul_zero,Real.log_one,zero_sub,Real.log_inv,Real.log_div ha.ne' hb.ne']
  ring

theorem radial_identity_integral :
    (∫ t in Ioi (0:ℝ), ((1+t)^2)⁻¹) = 1 := by
  let F := fun t:ℝ=> -(1+t)⁻¹
  have d (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivAt F (((1+t)^2)⁻¹) t := by
    have ht' : (0:ℝ) ≤ t := ht
    have dh := ((hasDerivAt_id t).const_add 1).inv (by dsimp; positivity)
    convert dh.neg using 1
    · rfl
    · simp [div_eq_mul_inv]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have den : Tendsto (fun t:ℝ=>1+t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    simpa [F] using den.inv_tendsto_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) hlim]
  norm_num [F]

#print axioms complex_normSq_radial
#print axioms radial_Mobius_integral
#print axioms radial_identity_integral
end
end LQG.SpinFoam

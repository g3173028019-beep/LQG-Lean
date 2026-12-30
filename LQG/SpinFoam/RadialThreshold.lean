import LQG.SpinFoam.CartanPropagator
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The hyperbolic Cartan radial density sinh²(r) times the p-th power of
the normalized CP¹ envelope r/sinh r has a finite integral for every p>2.
This is a radial integral on the Cartan half-line, not a proof of Haar polar
decomposition. No bound uniform in unboundedly many faces is inferred. -/
namespace LQG.SpinFoam
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

def radialWeight (p r : ℝ) : ℝ := sinh r ^ 2 * (r/sinh r)^p

private theorem radialWeight_nonneg (p : ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ radialWeight p r :=
  mul_nonneg (sq_nonneg _) (rpow_nonneg (div_pos hr (sinh_pos_iff.mpr hr)).le _)

theorem radial_near_bound {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hR : r ≤ 1) :
    radialWeight p r ≤ sinh 1 ^ 2 := by
  have hs := sinh_pos_iff.mpr hr
  have hpow := rpow_le_one (div_pos hr hs).le ((div_le_one hs).mpr (self_le_sinh_iff.mpr hr.le)) hp
  apply le_trans (mul_le_of_le_one_right (sq_nonneg _) hpow)
  exact (sq_le_sq₀ hs.le (sinh_pos_iff.mpr zero_lt_one).le).mpr (sinh_le_sinh.mpr hR)

theorem radial_tail_bound {p r : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ r) :
    radialWeight p r ≤ 4^p * (r^p * exp (-(p-2)*r)) := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hR
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have he : 0 < exp r := exp_pos _
  have heminus : exp (-r) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hlarge := add_one_le_exp r
  have hl : exp r ≤ 4*sinh r := by rw [sinh_eq]; linarith
  have hu : sinh r ≤ exp r := by rw [sinh_eq]; linarith [exp_pos (-r)]
  have hz : r/sinh r ≤ (4*r)/exp r := by
    apply (div_le_div_iff₀ hs he).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl hr.le]
  calc
    _ ≤ (exp r)^2 * ((4*r)/exp r)^p := mul_le_mul
      ((sq_le_sq₀ hs.le he.le).mpr hu) (rpow_le_rpow (div_pos hr hs).le hz hp)
      (rpow_nonneg (div_pos hr hs).le _) (sq_nonneg _)
    _ = _ := by
      rw [div_rpow (by positivity) he.le, mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,
        ← exp_mul, sq, ← exp_add]
      rw [show -(p-2)*r = (r+r)-(r*p) by ring,exp_sub]
      ring

theorem radial_Lp_integrable {p : ℝ} (hp : 2 < p) :
    IntegrableOn (radialWeight p) (Ioi 0) := by
  have hmeas : Measurable (radialWeight p) := by unfold radialWeight; fun_prop
  have near : IntegrableOn (radialWeight p) (Ioc 0 1) := by
    have hc : IntegrableOn (fun _ : ℝ => sinh 1 ^ 2) (Ioc 0 1) :=
      (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine hc.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (radialWeight_nonneg p hr.1)]
    exact radial_near_bound (by linarith) hr.1 hr.2
  have far : IntegrableOn (radialWeight p) (Ioi 1) := by
    have hm : IntegrableOn (fun r:ℝ => r^p * exp (-(p-2)*r)) (Ioi 0) := by
      simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) (b := p-2)
        (by linarith) zero_lt_one (by linarith))
    have hM0 : IntegrableOn (fun r : ℝ => 4^p * (r^p * exp (-(p-2)*r))) (Ioi 0) := hm.const_mul _
    have hM := hM0.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
    refine hM.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hr' : 1 < r := hr
    rw [Real.norm_eq_abs,abs_of_nonneg (radialWeight_nonneg p (by linarith))]
    exact radial_tail_bound (by linarith) hr'.le
  apply (near.union far).mono_set
  intro r (hr : 0 < r)
  by_cases h : r ≤ 1
  · exact Or.inl ⟨hr,h⟩
  · exact Or.inr (lt_of_not_ge h)

#print axioms radial_tail_bound
#print axioms radial_Lp_integrable
end
end LQG.SpinFoam

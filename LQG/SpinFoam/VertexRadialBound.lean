import LQG.SpinFoam.RelativeEnvelope
import LQG.SpinFoam.RadialThreshold
import LQG.SpinFoam.PortFiveStar
/-! The native coherent kernel envelope, evaluated on actual Haar SL₂(ℂ).
The external Bruhat-to-Cartan Jacobian is the missing measure bridge between
the positive half-line and the ten-edge four-simplex. -/
namespace LQG.SpinFoam
open MeasureTheory Set Real LightlikePort
open scoped ENNReal
noncomputable section

def sphericalENN (g : Frame) : ℝ≥0∞ := ENNReal.ofReal (sphericalBound (coshDist g))

theorem sphericalBound_measurable : Measurable sphericalBound := by
  unfold sphericalBound Real.arcosh
  change Measurable (fun x : ℝ => if Real.log (x+√(x^2-1))=0 then 1
    else Real.log (x+√(x^2-1))/Real.sinh (Real.log (x+√(x^2-1))))
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    measurable_const (by fun_prop)

theorem sphericalBound_pos (g : Frame) : 0 < sphericalBound (coshDist g) := by
  simp only [sphericalBound]
  split_ifs with h
  · exact zero_lt_one
  · have hr := (Real.arcosh_nonneg (coshDist_at_least_one g)).lt_of_ne (Ne.symm h)
    exact div_pos hr (sinh_pos_iff.mpr hr)

theorem inv_coshDist (g : Frame) : coshDist g⁻¹ = coshDist g := by
  change (‖(g⁻¹).val 0 0‖^2+‖(g⁻¹).val 0 1‖^2+‖(g⁻¹).val 1 0‖^2+‖(g⁻¹).val 1 1‖^2)/2=_ 
  have h : (g⁻¹).val=g.val.adjugate := rfl
  rw [h,Matrix.adjugate_fin_two]
  simp [coshDist]
  ring

theorem sphericalENN_inversion (g : Frame) : sphericalENN g⁻¹ = sphericalENN g := by
  simp only [sphericalENN,inv_coshDist]

theorem radial_group_integrable {p : ℝ} (hp : 2<p) :
    (∫⁻ g, sphericalENN g ^ p ∂haarC) < ⊤ := by
  let Φ := fun t : ℝ => ENNReal.ofReal (sphericalBound t) ^ p
  have hΦ : Measurable Φ := (ENNReal.measurable_ofReal.comp sphericalBound_measurable).pow_const p
  change (∫⁻ g, Φ (coshDist g) ∂haarC)<⊤
  rw [lintegral_coshDist_sinh hΦ]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have e (r : ℝ) (hr : r∈Ioi (0:ℝ)) : ENNReal.ofReal (sinh r ^ 2) * Φ (cosh r) =
      ENNReal.ofReal (radialWeight p r) := by
    have hr' : 0<r := hr
    simp only [Φ,sphericalBound,Real.arcosh_cosh hr'.le,if_neg hr'.ne']
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hr' (sinh_pos_iff.mpr hr')),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi e]
  exact (hasFiniteIntegral_iff_ofReal (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg (le_of_lt hr) (Real.sinh_pos_iff.mpr hr).le) _))).mp (radial_Lp_integrable hp).hasFiniteIntegral

theorem sphericalENN_measurable : Measurable sphericalENN :=
  ENNReal.measurable_ofReal.comp (sphericalBound_measurable.comp continuous_coshDist.measurable)

theorem ten_propagator_envelopes_finite :
    ∫⁻ G, linkProd (fun a b => sphericalENN ((gauge G a)⁻¹ * gauge G b)) ∂haar4 < ⊤ :=
  (lintegral_linkProd_le sphericalENN_measurable sphericalENN_inversion).trans_lt
    (ENNReal.pow_lt_top (radial_group_integrable (show (2:ℝ)<5/2 by norm_num)))

#print axioms radial_group_integrable
#print axioms ten_propagator_envelopes_finite
end
end LQG.SpinFoam

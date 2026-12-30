import LQG.SpinFoam.RepairScreenedMass
namespace LQG.SpinFoam.LightlikePort
open Real MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

private lemma screen_factor_ne_top : (ENNReal.ofReal (4*Real.pi^3))⁻¹ ≠ ⊤:=
  ENNReal.inv_ne_top.mpr (by positivity)

instance screenHaar_sigmaFinite : SigmaFinite screenHaar := by
  unfold screenHaar
  rw [←ENNReal.coe_toNNReal screen_factor_ne_top,Measure.coe_nnreal_smul]
  infer_instance

instance screenHaar_leftInvariant : screenHaar.IsMulLeftInvariant := by
  unfold screenHaar
  infer_instance

instance screenHaar_rightInvariant : screenHaar.IsMulRightInvariant := by
  unfold screenHaar
  infer_instance

theorem screenRadius_null:screenHaar {g:SL2C|screenRadius g=0}=0:=by
  let F:ℝ→ℝ≥0∞:=({0}:Set ℝ).indicator (fun _=>1)
  have hF:Measurable F:=measurable_const.indicator (measurableSet_singleton 0)
  have h:=screen_radial_lintegral F hF
  have he:(∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (Real.sinh r^2)*F r)=0:=by
    calc
      _=∫⁻r in Ioi (0:ℝ),(0:ℝ≥0∞):=by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro r hr
        simp [F,show r≠0 from ne_of_gt hr]
      _=0:=by simp
  have hE:(fun g=>F (screenRadius g))=({g:SL2C|screenRadius g=0}:Set SL2C).indicator 1:=by
    funext g
    by_cases hg:screenRadius g=0 <;> simp [F,hg]
  rw [hE,lintegral_indicator_one (measurableSet_eq_fun screenRadius_measurable measurable_const),he] at h
  exact h

theorem screenRadius_ae_pos:∀ᵐ g:SL2C ∂screenHaar,0<screenRadius g:=by
  apply ae_iff.mpr
  apply measure_mono_null _ screenRadius_null
  intro g hg
  exact le_antisymm (le_of_not_gt hg) (Real.arcosh_nonneg (coshDist_at_least_one g))

#print axioms screenRadius_ae_pos
end
end LQG.SpinFoam.LightlikePort

import LQG.SpinFoam.RepairScreenedSourceShort
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 100000

/-- True original full positive group form is integrable in the Bochner
sense as a consequence of the finite positive frame estimate. -/
theorem fullGreen_integral_from_bound(n:ℕ)(γ:ℝ)(B:Frame)(v:L2C)
    (h:∀w:L2C,
       (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G w) ∂screenHaar)≤
         ENNReal.ofReal (fullGreenConstant n*‖w‖^2)):
    Integrable (fun X:Frame=>screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v) screenHaar ∧
      (∫X:Frame,screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v ∂screenHaar)≤
        fullGreenConstant n*‖v‖^2:=by
  let F:Frame→ℝ:=fun X=>screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v
  have hm:Measurable F:=((screenWeight_measurable 1).comp (measurable_const.mul measurable_id)).mul
    (screenEnergy_meas n γ v)
  have hn(X:Frame):0≤F X:=mul_nonneg (screenWeight_nonneg _ _) (screenEnergy_nonneg n γ X v)
  have hb:=centered_fullGreen n γ B v h
  have hI:Integrable F screenHaar:=by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)
  have hC:0≤fullGreenConstant n*‖v‖^2:=by
    unfold fullGreenConstant
    have hL:0≤Real.log ((n:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 (H.trans_le hb)

#print axioms fullGreen_integral_from_bound
end
end LQG.SpinFoam.Magnetic

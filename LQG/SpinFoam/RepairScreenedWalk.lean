import LQG.SpinFoam.RepairScreenedWalkSwap
import LQG.SpinFoam.RepairScreenedGroupConvolution
import LQG.SpinFoam.RepairScreenedHaar
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 200000

/-- Genuine resolvent walk equality for the ORIGINAL EPRL projector,
on actual SL2C Haar: the double positive expectation has no hidden
measurable-section or unbounded-generator assumption. -/
theorem actual_screenWalk_resolvent(n:ℕ)(γ a b:ℝ)(ha:1<a)(hab:a<b)(v:L2C):
    ENNReal.ofReal (b^2-a^2)*screenWalk n γ a b v+
      ENNReal.ofReal (screenForm n γ b v)=ENNReal.ofReal (screenForm n γ a v):=by
  have hb:1<b:=ha.trans hab
  have hd:0<b^2-a^2:=by nlinarith [mul_pos (sub_pos.mpr hab) (show 0<b+a by linarith)]
  rw [screenWalk_swap,screenForm_lintegral n γ b hb,screenForm_lintegral n γ a ha]
  rw [←lintegral_const_mul']
  · rw [←lintegral_add_left]
    · apply lintegral_congr_ae
      filter_upwards [screenRadius_ae_pos] with T hT
      rw [actual_screen_group_lintegral a b T (by linarith) hab hT]
      have h1:0≤(screenWeight a T-screenWeight b T)/(b^2-a^2):=
        div_nonneg (sub_nonneg.mpr (screenWeight_antitone T hab.le)) hd.le
      rw [←mul_assoc, mul_comm (ENNReal.ofReal (b^2-a^2)) (ENNReal.ofReal (screenEnergy n γ T v)),
        mul_assoc,←ENNReal.ofReal_mul hd.le]
      rw [show (b^2-a^2)*((screenWeight a T-screenWeight b T)/(b^2-a^2))=screenWeight a T-screenWeight b T by field_simp [hd.ne']]
      rw [mul_comm (screenWeight b T),ENNReal.ofReal_mul (screenEnergy_nonneg n γ T v),←mul_add,
        ←ENNReal.ofReal_add (sub_nonneg.mpr (screenWeight_antitone T hab.le)) (screened_weight_nonneg b T),
        sub_add_cancel,←ENNReal.ofReal_mul (screenEnergy_nonneg n γ T v),mul_comm]
    · exact measurable_const.mul ((ENNReal.measurable_ofReal.comp (screenEnergy_meas n γ v)).mul
        (Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp
          (((screenWeight_measurable b).comp measurable_snd).mul
            ((screenWeight_measurable a).comp (measurable_snd.inv.mul measurable_fst))))))
  · exact ENNReal.ofReal_ne_top

lemma screenWalk_combined(n:ℕ)(γ a b:ℝ)(ha:1<a)(hab:a<b)(v:L2C):
    (∫⁻G:Frame,ENNReal.ofReal (screenWeight b G*
      (screenEnergy n γ 1 (screenU n γ G⁻¹ v)+(b^2-a^2)*screenForm n γ a (screenU n γ G⁻¹ v))) ∂screenHaar)=
      ENNReal.ofReal (screenForm n γ a v):=by
  have hb:1<b:=ha.trans hab
  have hd:0<b^2-a^2:=by nlinarith [mul_pos (sub_pos.mpr hab) (show 0<b+a by linarith)]
  have h1(G:Frame):ENNReal.ofReal (screenWeight b G*
      (screenEnergy n γ 1 (screenU n γ G⁻¹ v)+(b^2-a^2)*screenForm n γ a (screenU n γ G⁻¹ v)))=
      ENNReal.ofReal (screenWeight b G*screenEnergy n γ G v)+
      ENNReal.ofReal (b^2-a^2)*ENNReal.ofReal (screenWeight b G*screenForm n γ a (screenU n γ G⁻¹ v)):=by
    rw [screenEnergy_covariant,mul_one,mul_add,mul_left_comm (screenWeight b G),ENNReal.ofReal_add
      (mul_nonneg (screened_weight_nonneg b G) (screenEnergy_nonneg n γ G v))
      (mul_nonneg hd.le (mul_nonneg (screened_weight_nonneg b G) (screenForm_nonneg n γ a _))),
      ENNReal.ofReal_mul hd.le]
  simp_rw [h1]
  let f:Frame→ℝ≥0∞:=fun G=>ENNReal.ofReal (screenWeight b G*screenEnergy n γ G v)
  let g:Frame→ℝ≥0∞:=fun G=>ENNReal.ofReal (b^2-a^2)*ENNReal.ofReal (screenWeight b G*screenForm n γ a (screenU n γ G⁻¹ v))
  have hf:Measurable f:=ENNReal.measurable_ofReal.comp ((screenWeight_measurable b).mul (screenEnergy_meas n γ v))
  change (∫⁻G:Frame,f G+g G ∂screenHaar)=_
  rw [lintegral_add_left hf g]
  unfold f g
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←screenForm_lintegral n γ b hb,
    ←screenWalk_state n γ a b ha,add_comm,actual_screenWalk_resolvent n γ a b ha hab]

#print axioms actual_screenWalk_resolvent
#print axioms screenWalk_combined
end
end LQG.SpinFoam.Magnetic

import LQG.SpinFoam.RepairScreenedForm
import LQG.SpinFoam.RepairIntegratedSourceCauchy
import LQG.SpinFoam.RepairRelativeCartanCollision
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 150000

local instance : screenHaar.IsMulLeftInvariant:=by unfold screenHaar;infer_instance

def fullGreenConstant(n:ℕ):ℝ:=(33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1)

theorem centered_fullGreen(n:ℕ)(γ:ℝ)(B:Frame)(v:L2C)
    (h:∀w:L2C,
       (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G w) ∂screenHaar)≤
         ENNReal.ofReal (fullGreenConstant n*‖w‖^2)):
    (∫⁻X:Frame,ENNReal.ofReal (screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v) ∂screenHaar)≤
      ENNReal.ofReal (fullGreenConstant n*‖v‖^2):=by
  have htrans:=lintegral_mul_left_eq_self (μ:=screenHaar)
    (fun X:Frame=>ENNReal.ofReal (screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v)) B
  rw [←htrans]
  have e(X:Frame):ENNReal.ofReal (screenWeight 1 (B⁻¹*(B*X))*screenEnergy n γ (B*X) v)=
      ENNReal.ofReal (screenWeight 1 X*screenEnergy n γ X (screenU n γ B⁻¹ v)):=by
    rw [←mul_assoc,inv_mul_cancel,one_mul,screenEnergy_covariant]
  simp_rw [e]
  simpa only [screenU_norm] using h (screenU n γ B⁻¹ v)

lemma green_short_q_comparison(r:ℝ)(hr:0<r)(hr1:r≤1):
    LQG.SpinFoam.Edge.sourceSphericalWeight (r/2)≤
      (64*(1+Real.cosh 1)*Real.exp 1)*screenY 1 r:=by
  unfold LQG.SpinFoam.Edge.sourceSphericalWeight phiRadial screenY
  rw [show 2*(r/2)=r by ring,if_pos hr1]
  have hs:0<Real.sinh r:=Real.sinh_pos_iff.mpr hr
  have hcosh:0<1+Real.cosh 1:=by positivity
  have hE:1≤Real.exp 1*Real.exp (-r):=by rw [←Real.exp_add];exact Real.one_le_exp (by linarith)
  field_simp [hs.ne',hr.ne']
  nlinarith [mul_nonneg hcosh.le (sub_nonneg.mpr hr1),
    mul_nonneg (mul_nonneg hcosh.le (show 0≤r by positivity)) (sub_nonneg.mpr hE)]

/-- Actual source short-distance weight, original projector and
true arbitrary centre. It is controlled by the full Green form.
The long-distance phi component is NOT conflated with the faster
decay of the Green kernel. -/
theorem actual_short_source_frame(n:ℕ)(γ:ℝ)(B:Frame)(v:L2C)
    (h:∀w:L2C,
       (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G w) ∂screenHaar)≤
         ENNReal.ofReal (fullGreenConstant n*‖w‖^2)):
    (∫⁻X in {X:Frame|0<screenRadius (B⁻¹*X)∧screenRadius (B⁻¹*X)≤1},
       ENNReal.ofReal (LQG.SpinFoam.Edge.sourceSphericalWeight (screenRadius (B⁻¹*X)/2)*
        screenEnergy n γ X v) ∂screenHaar)≤
      ENNReal.ofReal ((64*(1+Real.cosh 1)*Real.exp 1)*fullGreenConstant n*‖v‖^2):=by
  let K:ℝ:=64*(1+Real.cosh 1)*Real.exp 1
  have hK:0≤K:=by unfold K;positivity
  let S: Set Frame:={X:Frame|0<screenRadius (B⁻¹*X)∧screenRadius (B⁻¹*X)≤1}
  have hrMeas:Measurable (fun X:Frame=>screenRadius (B⁻¹*X)):=
    screenRadius_measurable.comp (measurable_const.mul measurable_id)
  have hm:MeasurableSet S:=by
    change MeasurableSet ({X:Frame|0<screenRadius (B⁻¹*X)}∩{X:Frame|screenRadius (B⁻¹*X)≤1})
    exact (measurableSet_lt measurable_const hrMeas).inter (measurableSet_le hrMeas measurable_const)
  calc
    _≤∫⁻X in S,ENNReal.ofReal (K*(screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v)) ∂screenHaar:=by
      apply setLIntegral_mono' hm
      intro X hX
      have hq:=green_short_q_comparison (screenRadius (B⁻¹*X)) hX.1 hX.2
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hq (screenEnergy_nonneg n γ X v)
    _≤∫⁻X:Frame,ENNReal.ofReal (K*(screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v)) ∂screenHaar:=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _≤_:=by
      simp_rw [ENNReal.ofReal_mul hK]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _≤ENNReal.ofReal K*ENNReal.ofReal (fullGreenConstant n*‖v‖^2):=by gcongr;exact centered_fullGreen n γ B v h
           _=_:=by rw [←ENNReal.ofReal_mul hK];congr 1;ring

#print axioms centered_fullGreen
#print axioms actual_short_source_frame
end
end LQG.SpinFoam.Magnetic

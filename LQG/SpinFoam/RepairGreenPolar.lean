import LQG.SpinFoam.RepairGreenPositiveCartan
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Set Real LightlikePort Edge
open LQG.Kinematics.Graph
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 130000

def angularL (F:Frame→ℝ≥0∞)(G:Frame):ℝ≥0∞:=
  ∫⁻u:SU2,F (SL2C.ofSU2 u*G) ∂H

lemma angularL_meas (F:Frame→ℝ≥0∞)(hF:Measurable F):
    Measurable (angularL F):=by
  unfold angularL
  apply Measurable.lintegral_prod_right
  exact hF.comp ((SL2C.continuous_ofSU2.comp continuous_snd).mul continuous_fst).measurable

lemma angularL_radial (F:Frame→ℝ≥0∞)
    (hF:∀G:Frame,∀v:SU2,F (G*SL2C.ofSU2 v)=F G)(G:Frame):
    angularL F G=angularL F (diagR (Real.arcosh (coshDist G))):=by
  obtain ⟨u,v,h⟩:=green_positive_cartan G
  conv_lhs => rw [h]
  unfold angularL
  simp_rw [←mul_assoc,hF]
  have e:(fun x:SU2=>F (SL2C.ofSU2 x*(SL2C.ofSU2 u*diagR (Real.arcosh (coshDist G)))) )=
      fun x:SU2=>F (SL2C.ofSU2 (x*u)*diagR (Real.arcosh (coshDist G))):=by
    funext x
    rw [←mul_assoc,map_mul]
  simp_rw [mul_assoc] at *
  have h2:∀ x:SU2,F (SL2C.ofSU2 x*(SL2C.ofSU2 u*diagR (Real.arcosh (coshDist G)))) =
      F (SL2C.ofSU2 (x*u)*diagR (Real.arcosh (coshDist G))) := congrFun e
  simp_rw [h2]
  exact lintegral_mul_right_eq_self (μ:=H) (fun x:SU2=>F (SL2C.ofSU2 x*diagR (Real.arcosh (coshDist G)))) u

/-- Ordinary Lorentzian Haar measure, actual compact Haar probability,
and exact Cartan radial law. This is the genuine polar decomposition
for all right-invariant nonnegative measurable original functions. -/
theorem actual_green_polar_lintegral(F:Frame→ℝ≥0∞)(hF:Measurable F)
    (hRight:∀G:Frame,∀v:SU2,F (G*SL2C.ofSU2 v)=F G):
    (∫⁻G:Frame,F G ∂haarC)=ENNReal.ofReal (4*Real.pi^3)*
      ∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (Real.sinh r^2)*angularL F (diagR r):=by
  have hm:Measurable (Function.uncurry fun G:Frame=>fun u:SU2=>F (SL2C.ofSU2 u*G)):=
    hF.comp ((SL2C.continuous_ofSU2.comp continuous_snd).mul continuous_fst).measurable
  have hA:(∫⁻G:Frame,angularL F G ∂haarC)=∫⁻G:Frame,F G ∂haarC:=by
    unfold angularL
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp_rw [lintegral_mul_left_eq_self]
    simp
  let Φ:ℝ→ℝ≥0∞:=fun x=>angularL F (diagR (Real.arcosh x))
  have hc:Continuous diagR:=by
    apply continuous_induced_rng.mpr
    change Continuous (fun r:ℝ=>(diagR r).val)
    rw [show (fun r:ℝ=>(diagR r).val)=fun r:ℝ=>!![(Real.exp (r/2):ℂ),0;0,(Real.exp (-(r/2)):ℂ)] from funext coe_diagR]
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hp:Measurable Φ:=(angularL_meas F hF).comp (hc.measurable.comp (show Measurable Real.arcosh by unfold Real.arcosh;fun_prop))
  rw [←hA]
  have he:(fun G:Frame=>angularL F G)=fun G:Frame=>Φ (coshDist G):=funext (angularL_radial F hRight)
  rw [he]
  rw [lintegral_coshDist_sinh hp]
  apply congrArg (fun x:ℝ≥0∞=>ENNReal.ofReal (4*Real.pi^3)*x)
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ENNReal.ofReal (Real.sinh r^2)*angularL F (diagR (Real.arcosh (Real.cosh r)))=
    ENNReal.ofReal (Real.sinh r^2)*angularL F (diagR r)
  rw [Real.arcosh_cosh hr.le]

#print axioms actual_green_polar_lintegral
end
end LQG.SpinFoam.Magnetic

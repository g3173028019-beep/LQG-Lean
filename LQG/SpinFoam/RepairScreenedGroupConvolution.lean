import LQG.SpinFoam.RepairScreenedConvolution
import LQG.SpinFoam.RepairGreenPolar
import LQG.SpinFoam.VertexRadialBound
namespace LQG.SpinFoam.LightlikePort
open Real MeasureTheory Set Filter
open LQG.SpinFoam LQG.SpinFoam.Magnetic
open LQG.Kinematics.Graph
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 250000

lemma screenWeight_K (a:ℝ)(u v:SU2compact)(g:SL2C):
    screenWeight a (SL2C.ofSU2 u*g*SL2C.ofSU2 v)=screenWeight a g:=by
  unfold screenWeight screenRadius
  rw [coshDist_SU2_mul_mul]

lemma screenWeight_left (a:ℝ)(u:SU2compact)(g:SL2C):
    screenWeight a (SL2C.ofSU2 u*g)=screenWeight a g:=by
  simpa using screenWeight_K a u 1 g
lemma screenWeight_right (a:ℝ)(v:SU2compact)(g:SL2C):
    screenWeight a (g*SL2C.ofSU2 v)=screenWeight a g:=by
  simpa using screenWeight_K a 1 v g
lemma screenRadius_inv (g:SL2C):screenRadius g⁻¹=screenRadius g:=by
  unfold screenRadius
  rw [inv_coshDist]
lemma screenWeight_inv (a:ℝ)(g:SL2C):screenWeight a g⁻¹=screenWeight a g:=by
  unfold screenWeight
  rw [screenRadius_inv]
lemma screenWeight_diagR (a r:ℝ)(hr:0≤r):screenWeight a (diagR r)=screenY a r:=by
  unfold screenWeight screenRadius
  rw [coshDist_diagR,Real.arcosh_cosh hr]

lemma screenAngular_pos (a r s:ℝ)(ha:0<a)(hr:0<r)(hs:0<s):
    0<screenAngular a r s:=by
  rw [screenAngular_formula a r s ha hr hs]
  have h:|r-s|<r+s:=abs_lt.mpr (by constructor <;> linarith)
  apply div_pos
  · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  · exact mul_pos (mul_pos (mul_pos (by norm_num) ha) (sinh_pos_iff.mpr hr)) (sinh_pos_iff.mpr hs)

lemma screenAngular_comm (a r s:ℝ)(ha:0<a)(hr:0<r)(hs:0<s):
    screenAngular a r s=screenAngular a s r:=by
  rw [screenAngular_formula a r s ha hr hs,screenAngular_formula a s r ha hs hr,abs_sub_comm,add_comm r s]
  ring

theorem screen_angular_lintegral (a r s:ℝ)(ha:0<a)(hr:0<r)(hs:0<s):
    (∫⁻U:SU2compact,ENNReal.ofReal (screenWeight a (diagR r*SL2C.ofSU2 U*diagR s)) ∂H)=
      ENNReal.ofReal (screenAngular a r s):=by
  have hi:Integrable (fun U:SU2compact=>screenWeight a (diagR r*SL2C.ofSU2 U*diagR s)) H:=by
    by_contra h
    have e:=screen_angular_haar a r s hr hs
    rw [integral_undef h] at e
    exact (screenAngular_pos a r s ha hr hs).ne' e.symm
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun U=>screenWeight_nonneg a _),
      screen_angular_haar a r s hr hs]

/-- Original hyperbolic screened convolution after the checked exact
Cartan polar disintegration. All angular Haar, noncompact radial
integrations, and the true relative group point are retained. -/
theorem actual_screen_group_lintegral (a b:ℝ)(x:SL2C)(ha:0<a)(hab:a<b)
    (hs:0<screenRadius x):
    (∫⁻g,ENNReal.ofReal (screenWeight b g*screenWeight a (g⁻¹*x)) ∂screenHaar)=
      ENNReal.ofReal ((screenWeight a x-screenWeight b x)/(b^2-a^2)):=by
  let s:=screenRadius x
  let F:Frame→ℝ≥0∞:=fun g=>ENNReal.ofReal (screenWeight b g*screenWeight a (x⁻¹*g))
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp
    ((screenWeight_measurable b).mul ((screenWeight_measurable a).comp (measurable_const.mul measurable_id)))
  have hRight:∀G:Frame,∀v:SU2,F (G*SL2C.ofSU2 v)=F G:=by
    intro G v
    unfold F
    rw [screenWeight_right,←mul_assoc,screenWeight_right]
  have he:∀g:SL2C,ENNReal.ofReal (screenWeight b g*screenWeight a (g⁻¹*x))=F g:=by
    intro g
    unfold F
    rw [←screenWeight_inv a (g⁻¹*x),mul_inv_rev,inv_inv]
  simp_rw [he]
  unfold screenHaar
  rw [lintegral_smul_measure,actual_green_polar_lintegral F hF hRight,
    smul_eq_mul,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
  obtain ⟨u,v,hx⟩:=green_positive_cartan x⁻¹
  change x⁻¹=SL2C.ofSU2 u*diagR (screenRadius x⁻¹)*SL2C.ofSU2 v at hx
  rw [screenRadius_inv] at hx
  have hA(r:ℝ)(hr:0<r):angularL F (diagR r)=
      ENNReal.ofReal (screenY b r)*ENNReal.ofReal (screenAngular a r s):=by
    have E(k:SU2):F (SL2C.ofSU2 k*diagR r)=ENNReal.ofReal (screenY b r)*
        ENNReal.ofReal (screenWeight a (diagR s*SL2C.ofSU2 (v*k)*diagR r)):=by
      unfold F
      rw [screenWeight_left,screenWeight_diagR b r hr.le]
      have H:x⁻¹*(SL2C.ofSU2 k*diagR r)=SL2C.ofSU2 u*(diagR s*SL2C.ofSU2 (v*k)*diagR r):=by
        rw [hx,map_mul]
        simp only [s,mul_assoc]
      rw [H,screenWeight_left,ENNReal.ofReal_mul (screenY_nonneg b r hr.le)]
    unfold angularL
    simp_rw [E]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_left_eq_self (μ:=H) (fun k:SU2=>ENNReal.ofReal (screenWeight a (diagR s*SL2C.ofSU2 k*diagR r))) v,
      screen_angular_lintegral a s r ha hs hr,screenAngular_comm a s r ha hs hr]
  have h:=actual_screen_radial_convolution a b s ha hab hs
  have eqRad:(∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (Real.sinh r^2)*angularL F (diagR r))=
        ∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (screenY b r*sinh r^2*screenAngular a r s):=by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change ENNReal.ofReal (sinh r^2)*angularL F (diagR r)=_
    rw [hA r hr,←ENNReal.ofReal_mul (screenY_nonneg b r hr.le),
      ←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [eqRad,←ofReal_integral_eq_lintegral_ofReal h.1]
  · change ENNReal.ofReal (screenRadialConvolution a b s)=_
    rw [h.2]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (screenY_nonneg b r hr.le) (sq_nonneg _)) (screenAngular_pos a r s ha hr hs).le

theorem actual_screen_group_convolution (a b:ℝ)(x:SL2C)(ha:0<a)(hab:a<b)
    (hs:0<screenRadius x):
    Integrable (fun g:SL2C=>screenWeight b g*screenWeight a (g⁻¹*x)) screenHaar ∧
      (∫g,screenWeight b g*screenWeight a (g⁻¹*x) ∂screenHaar)=
        (screenWeight a x-screenWeight b x)/(b^2-a^2):=by
  have hn(g:SL2C):0≤screenWeight b g*screenWeight a (g⁻¹*x):=
    mul_nonneg (screenWeight_nonneg b g) (screenWeight_nonneg a _)
  have hi:Integrable (fun g:SL2C=>screenWeight b g*screenWeight a (g⁻¹*x)) screenHaar:=by
    refine ⟨((screenWeight_measurable b).mul
      ((screenWeight_measurable a).comp (measurable_inv.mul measurable_const))).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have E(g:SL2C):‖screenWeight b g*screenWeight a (g⁻¹*x)‖=screenWeight b g*screenWeight a (g⁻¹*x):=
      Real.norm_of_nonneg (hn g)
    simp_rw [E,actual_screen_group_lintegral a b x ha hab hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)
  rw [actual_screen_group_lintegral a b x ha hab hs] at H
  have hR:0≤(screenWeight a x-screenWeight b x)/(b^2-a^2):=by
    unfold screenWeight screenY
    have e:Real.exp (-b*screenRadius x)≤Real.exp (-a*screenRadius x):=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right e (sinh_pos_iff.mpr hs).le))
      (by nlinarith)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) hR).mp H

#print axioms actual_screen_group_lintegral
#print axioms actual_screen_group_convolution
end
end LQG.SpinFoam.LightlikePort

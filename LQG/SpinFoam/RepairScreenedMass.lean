import LQG.SpinFoam.RepairScreenedAngular
namespace LQG.SpinFoam.LightlikePort
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 250000

/-- Actual normalized Haar radial pushforward, using checked Bruhat
Haar measure rather than imposing a radial averaging law. -/
theorem screen_radial_lintegral(F:ℝ→ℝ≥0∞)(hF:Measurable F):
    (∫⁻ g, F (screenRadius g) ∂screenHaar)=
      ∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (sinh r^2)*F r:=by
  unfold screenHaar screenRadius
  rw [lintegral_smul_measure]
  have h:=lintegral_coshDist_sinh (Φ:=fun q:ℝ=>F (Real.arcosh q))
    (hF.comp (by unfold Real.arcosh;fun_prop))
  rw [h,smul_eq_mul,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ENNReal.ofReal (sinh r^2)*F (Real.arcosh (Real.cosh r))=ENNReal.ofReal (sinh r^2)*F r
  rw [Real.arcosh_cosh hr.le]

lemma screen_mass_formula_radical (a r:ℝ):
    Real.exp (-a*r)*sinh r=(Real.exp ((1-a)*r)-Real.exp ((-1-a)*r))/2:=by
  rw [sinh_eq,←mul_div_assoc,mul_sub,←Real.exp_add,←Real.exp_add]
  rw [show -a*r+r=(1-a)*r by ring,show -a*r+(-r)=(-1-a)*r by ring]

theorem screen_mass_radial (a:ℝ)(ha:1<a):
    IntegrableOn (fun r:ℝ=>Real.exp (-a*r)*sinh r) (Ioi 0) ∧
      (∫r in Ioi (0:ℝ),Real.exp (-a*r)*sinh r)=1/(a^2-1):=by
  have h1:=integrableOn_exp_mul_Ioi (show 1-a<0 by linarith) 0
  have h2:=integrableOn_exp_mul_Ioi (show -1-a<0 by linarith) 0
  simp_rw [screen_mass_formula_radical]
  refine ⟨(h1.sub h2).div_const 2,?_⟩
  rw [integral_div,integral_sub h1 h2,integral_exp_mul_Ioi (show 1-a<0 by linarith),
    integral_exp_mul_Ioi (show -1-a<0 by linarith)]
  simp only [mul_zero,exp_zero]
  have hne:a^2-1≠0:=by nlinarith
  field_simp [hne,show 1-a≠0 by linarith,show -1-a≠0 by linarith]
  ring

theorem screen_mass_lintegral (a:ℝ)(ha:1<a):
    (∫⁻ g,ENNReal.ofReal (screenWeight a g) ∂screenHaar)=ENNReal.ofReal (1/(a^2-1)):=by
  unfold screenWeight
  rw [screen_radial_lintegral (fun r=>ENNReal.ofReal (screenY a r))
    (ENNReal.measurable_ofReal.comp (screenY_measurable a))]
  have e:(∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (sinh r^2)*ENNReal.ofReal (screenY a r))=
      ∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-a*r)*sinh r):=by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change ENNReal.ofReal (sinh r^2)*ENNReal.ofReal (screenY a r)=ENNReal.ofReal (Real.exp (-a*r)*sinh r)
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [pow_two, mul_comm (sinh r * sinh r),←mul_assoc,screen_exp_product a hr]
  rw [e,←ofReal_integral_eq_lintegral_ofReal (screen_mass_radial a ha).1]
  · rw [(screen_mass_radial a ha).2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_pos _).le (sinh_nonneg_iff.mpr hr.le)

theorem screenWeight_integrable (a:ℝ)(ha:1<a):
    Integrable (screenWeight a) screenHaar:=by
  refine ⟨(screenWeight_measurable a).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (screenWeight_nonneg a _)]
  rw [screen_mass_lintegral a ha]
  exact ENNReal.ofReal_lt_top

theorem actual_screen_mass (a:ℝ)(ha:1<a):
    (∫g,screenWeight a g ∂screenHaar)=1/(a^2-1):=by
  have h:=ofReal_integral_eq_lintegral_ofReal (screenWeight_integrable a ha)
       (Filter.Eventually.of_forall (screenWeight_nonneg a))
  rw [screen_mass_lintegral a ha] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (screenWeight_nonneg a))
      (div_nonneg zero_le_one (by nlinarith : (0:ℝ)≤a^2-1))).mp h

#print axioms screen_radial_lintegral
#print axioms actual_screen_mass
end
end LQG.SpinFoam.LightlikePort

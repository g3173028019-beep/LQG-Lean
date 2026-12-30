import LQG.Phenomenology.SolvableClockWDWPreparedReadout

/-! # Exact finite-window probability and absence of missing outgoing mass
For the unit preparation from the preceding leaf, the expanding front is
not a delta distribution: it leaves precisely 1/2+1/π of all Born
probability in one packet width. Arbitrarily large centered bins capture
arbitrarily close to the full norm. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def prepPrimitive(a x:ℝ):ℝ:=(Real.arctan (x/a)+a*x/(a^2+x^2))/Real.pi

theorem primitive_slope {a:ℝ}(ha:0<a)(x:ℝ):
    HasDerivAt (prepPrimitive a) (prepDensity a x) x:=by
  have hA:HasDerivAt (fun u:ℝ=>u/a) (1/a) x:=(hasDerivAt_id x).div_const a
  have hD:HasDerivAt (fun u:ℝ=>a^2+u^2) (2*x) x:=by simpa using (hasDerivAt_pow 2 x).const_add (a^2)
  have den:a^2+x^2≠0:=(add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg x)).ne'
  have d:=(((Real.hasDerivAt_arctan (x/a)).comp x hA).add (((hasDerivAt_id x).const_mul a).div hD den)).div_const Real.pi
  apply d.congr_deriv
  unfold prepDensity;dsimp only [id_eq];field_simp [ha.ne',den,Real.pi_ne_zero,show 1+(x/a)^2≠0 by positivity];ring

theorem finite_answer {a:ℝ}(ha:0<a)(l r:ℝ):
    (∫x in l..r,prepDensity a x)=prepPrimitive a r-prepPrimitive a l:=by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>primitive_slope ha x)
  apply Continuous.intervalIntegrable
  have den:∀x:ℝ,(a^2+x^2)^2≠0:=fun x=>(by positivity)
  unfold prepDensity;fun_prop (disch:=exact den _)

theorem primitive_odd (a x:ℝ):prepPrimitive a (-x)= -prepPrimitive a x:=by
  unfold prepPrimitive;rw [neg_div,Real.arctan_neg];ring

theorem one_width_probability {a:ℝ}(ha:Real.pi/2<a):
    Tendsto (fun τ:ℝ=>sharpDetector (prepared a) τ τ (-a) a) atTop (𝓝 (1/2+1/Real.pi)):=by
  have h:0<a:=by linarith only [ha,Real.pi_pos]
  have p:=prepared_detector ha (show -a≤a by linarith)
  rw [finite_answer h,primitive_odd,prepPrimitive,div_self h.ne',Real.arctan_one] at p
  convert p using 2;field_simp [h.ne',Real.pi_ne_zero];ring

theorem primitive_infty {a:ℝ}(ha:0<a):Tendsto (prepPrimitive a) atTop (𝓝 (1/2)):=by
  have x:Tendsto (fun r:ℝ=>r/a) atTop atTop:=tendsto_id.atTop_div_const ha
  have A:=(Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp x
  have i:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have d:=(i.const_mul a).div (tendsto_const_nhds (x:=a^2) |>.mul (i.pow 2) |>.add_const 1) (by norm_num)
  have z:Tendsto (fun r:ℝ=>a*r/(a^2+r^2)) atTop (𝓝 0):=by
    norm_num at d;apply d.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change (a*r⁻¹)/(a^2*(r^2)⁻¹+1)=_;field_simp [hr.ne']
  have T:=(A.add z).div_const Real.pi
  rw [show (Real.pi/2+0)/Real.pi=1/2 by field_simp [Real.pi_ne_zero] <;> ring] at T
  exact T

theorem all_mass {a:ℝ}(ha:0<a):Tendsto (fun r:ℝ=>∫x in (-r)..r,prepDensity a x) atTop (𝓝 1):=by
  simp_rw [finite_answer ha,primitive_odd,sub_neg_eq_add]
  convert (primitive_infty ha).add (primitive_infty ha) using 2 <;> norm_num

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.one_width_probability
#print axioms LQG.Phenomenology.ClockReturn.WDW.all_mass

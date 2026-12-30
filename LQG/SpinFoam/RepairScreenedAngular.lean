import LQG.SpinFoam.RepairGreenAngularDistance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace LQG.SpinFoam.LightlikePort
open Matrix Complex Real MeasureTheory Set
open LQG.Kinematics.Graph LQG.SpinFoam.CompactChartMeasure
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 200000

def screenHaar : Measure SL2C := (ENNReal.ofReal (4*Real.pi^3))⁻¹ • haarC
def screenRadius (g:SL2C):ℝ := Real.arcosh (coshDist g)
def screenY (a r:ℝ):ℝ := Real.exp (-a*r)/Real.sinh r
def screenWeight (a:ℝ)(g:SL2C):ℝ := screenY a (screenRadius g)

theorem screenY_measurable (a:ℝ):Measurable (screenY a):=by unfold screenY;fun_prop
theorem screenRadius_measurable : Measurable screenRadius:=
  ((show Measurable Real.arcosh by unfold Real.arcosh;fun_prop).comp continuous_coshDist.measurable)
theorem screenWeight_measurable (a:ℝ):Measurable (screenWeight a):=
  (screenY_measurable a).comp screenRadius_measurable
theorem screenY_nonneg (a r:ℝ)(hr:0≤r):0≤screenY a r:=
  div_nonneg (Real.exp_pos _).le (sinh_nonneg_iff.mpr hr)
theorem screenWeight_nonneg (a:ℝ)(g:SL2C):0≤screenWeight a g:=
  screenY_nonneg a _ (Real.arcosh_nonneg (coshDist_at_least_one g))

def screenAngular (a r s:ℝ):ℝ :=
  (∫u in |r-s|..(r+s),screenY a u*Real.sinh u)/(2*Real.sinh r*Real.sinh s)

private theorem screen_col0 (U : SU2compact) :
    normSq (U.val 0 0) + normSq (U.val 1 0) = 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) (SU2_star_mul U)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_re,
    Complex.normSq_apply, pow_two] using h

/-- Actual SU2 angular integration with the same geometric Haar and
screening kernel as the direct resolvent proof. -/
theorem screen_angular_haar (a r s:ℝ)(hr:0<r)(hs:0<s):
    (∫ U : SU2compact,screenWeight a (diagR r*SL2C.ofSU2 U*diagR s) ∂H)=
      screenAngular a r s := by
  unfold screenWeight screenRadius
  let F : ℝ → ℝ := fun q => screenY a (Real.arcosh q)
  let c : ℝ := -2 * Real.sinh r * Real.sinh s
  let d : ℝ := Real.cosh (r+s)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.sinh_pos_iff.mpr hr).ne') (Real.sinh_pos_iff.mpr hs).ne'
  have hm : Measurable F := by unfold F screenY Real.arcosh; fun_prop
  have hmap : (∫ U : SU2compact, F (c * hopfSecond U + d) ∂H) =
      ∫ x in (0:ℝ)..1, F (c*x+d) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h := integral_map (μ:=H) hopfSecond_cont.measurable.aemeasurable
      (f := fun x : ℝ => F (c*x+d)) (hm.comp (by fun_prop)).aestronglyMeasurable
    rw [hopfSecond_uniform, uniform01] at h
    exact h.symm
  have hstart : c*0+d = Real.cosh (r+s) := by simp [d]
  have hend : c*1+d = Real.cosh |r-s| := by
    rw [Real.cosh_abs, Real.cosh_sub]
    simp only [c, d, Real.cosh_add, mul_one]
    ring
  have hcv : (∫ u in |r-s|..(r+s), screenY a u * Real.sinh u) =
      ∫ q in (Real.cosh |r-s|)..(Real.cosh (r+s)), F q := by
    have hh : |r-s| ≤ r+s := abs_le.mpr (by constructor <;> linarith)
    have ht := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a:=|r-s|) (b:=r+s) (f:=Real.cosh) (f':=Real.sinh) (g:=F)
      Real.continuous_cosh.continuousOn (fun x _ => Real.hasDerivAt_cosh x)
      (fun x hx => Real.sinh_nonneg_iff.mpr (by
        rw [min_eq_left hh] at hx
        exact abs_nonneg (r-s) |>.trans hx.1.le))
    rw [← ht]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hh] at hx
    simp only [Function.comp_apply, F, Real.arcosh_cosh ((abs_nonneg (r-s)).trans hx.1)]
  calc
    _ = ∫ U : SU2compact, F (c * hopfSecond U + d) ∂H := by
      apply integral_congr_ae
      filter_upwards [] with U
      change F (coshDist (diagR r * SL2C.ofSU2 U * diagR s)) = _
      congr 1
      rw [green_angular_distance]
      have hcol := screen_col0 U
      unfold c d hopfSecond
      rw [Real.cosh_add]
      linear_combination (2 * Real.sinh r * Real.sinh s) * hcol
    _ = ∫ x in (0:ℝ)..1, F (c*x+d) := hmap
    _ = c⁻¹ • ∫ q in (c*0+d)..(c*1+d), F q :=
      intervalIntegral.integral_comp_mul_add F hc d
    _ = screenAngular a r s := by
      rw [hstart, hend, intervalIntegral.integral_symm, ← hcv]
      unfold screenAngular c
      rw [smul_eq_mul]
      ring


    
lemma screen_exp_product (a:ℝ){u:ℝ}(hu:0<u):screenY a u*Real.sinh u=Real.exp (-a*u):=by
  unfold screenY
  field_simp [(sinh_pos_iff.mpr hu).ne']

theorem screenAngular_formula (a r s:ℝ)(ha:0<a)(hr:0<r)(hs:0<s):
    screenAngular a r s=
      (Real.exp (-a*|r-s|)-Real.exp (-a*(r+s)))/(2*a*Real.sinh r*Real.sinh s):=by
  unfold screenAngular
  have hb:|r-s|≤r+s:=abs_le.mpr (by constructor <;> linarith)
  have he:(∫u in |r-s|..(r+s),screenY a u*Real.sinh u)=
      (∫u in |r-s|..(r+s),Real.exp (-a*u)):=by
    rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact screen_exp_product a (lt_of_le_of_lt (abs_nonneg _) hu.1)
  rw [he]
  have hd(u:ℝ):HasDerivAt (fun x:ℝ=>Real.exp (-a*x)/(-a)) (Real.exp (-a*u)) u:=by
    have h:=((Real.hasDerivAt_exp (-a*u)).comp u ((hasDerivAt_id u).const_mul (-a))).div_const (-a)
    convert h using 1
    · rfl
    · field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hd u)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  field_simp [ha.ne',(sinh_pos_iff.mpr hr).ne',(sinh_pos_iff.mpr hs).ne']
  ring

theorem actual_screen_angular_formula (a r s:ℝ)(ha:0<a)(hr:0<r)(hs:0<s):
    (∫ U : SU2compact,screenWeight a (diagR r*SL2C.ofSU2 U*diagR s) ∂H)=
      (Real.exp (-a*|r-s|)-Real.exp (-a*(r+s)))/(2*a*Real.sinh r*Real.sinh s):=by
  rw [screen_angular_haar a r s hr hs,screenAngular_formula a r s ha hr hs]

#print axioms actual_screen_angular_formula
end
end LQG.SpinFoam.LightlikePort

import LQG.SpinFoam.RepairScreenedMass
namespace LQG.SpinFoam.LightlikePort
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 250000

def screenFirst (a b s r:ℝ):ℝ:=Real.exp (-b*r)*Real.exp (-a*|s-r|)
def screenSecond (a b s r:ℝ):ℝ:=Real.exp (-b*r)*Real.exp (-a*(s+r))

lemma screenFirst_before (a b s r:ℝ)(hr:r≤s):
    screenFirst a b s r=Real.exp (-a*s)*Real.exp ((a-b)*r):=by
  unfold screenFirst
  rw [abs_of_nonneg (sub_nonneg.mpr hr),←Real.exp_add,←Real.exp_add]
  congr 1
  ring

lemma screenFirst_after (a b s r:ℝ)(hr:s≤r):
    screenFirst a b s r=Real.exp (a*s)*Real.exp (-(a+b)*r):=by
  unfold screenFirst
  rw [abs_of_nonpos (sub_nonpos.mpr hr),←Real.exp_add,←Real.exp_add]
  congr 1
  ring

lemma screenSecond_eq (a b s r:ℝ):
    screenSecond a b s r=Real.exp (-a*s)*Real.exp (-(a+b)*r):=by
  unfold screenSecond
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring

lemma screen_interval_exp (c s:ℝ)(hc:c≠0):
    (∫r in 0..s,Real.exp (c*r))=(Real.exp (c*s)-1)/c:=by
  have hd(u:ℝ):HasDerivAt (fun x:ℝ=>Real.exp (c*x)/c) (Real.exp (c*u)) u:=by
    have h:=((Real.hasDerivAt_exp (c*u)).comp u ((hasDerivAt_id u).const_mul c)).div_const c
    convert h using 1
    · rfl
    · field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hd u)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero,exp_zero]
  ring

/-- First actual screened radial convolution term, split at real
center separation s, including integrability and the infinite tail. -/
theorem screenFirst_integral (a b s:ℝ)(ha:0<a)(hab:a<b)(hs:0<s):
    IntegrableOn (screenFirst a b s) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),screenFirst a b s r)=
      (Real.exp (-a*s)-Real.exp (-b*s))/(b-a)+Real.exp (-b*s)/(a+b):=by
  have h1:IntegrableOn (fun r:ℝ=>Real.exp (-a*s)*Real.exp ((a-b)*r)) (Ioc 0 s):=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 s).1
  have h2:IntegrableOn (fun r:ℝ=>Real.exp (a*s)*Real.exp (-(a+b)*r)) (Ioi s):=
    (integrableOn_exp_mul_Ioi (show -(a+b)<0 by linarith) s).const_mul _
  have e1:screenFirst a b s=ᵐ[volume.restrict (Ioc 0 s)] (fun r=>Real.exp (-a*s)*Real.exp ((a-b)*r)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact screenFirst_before a b s r hr.2
  have e2:screenFirst a b s=ᵐ[volume.restrict (Ioi s)] (fun r=>Real.exp (a*s)*Real.exp (-(a+b)*r)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact screenFirst_after a b s r hr.le
  have I1:IntegrableOn (screenFirst a b s) (Ioc 0 s):=h1.congr e1.symm
  have I2:IntegrableOn (screenFirst a b s) (Ioi s):=h2.congr e2.symm
  have hu:Ioc 0 s ∪ Ioi s=Ioi (0:ℝ):=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      by_cases hxs:x≤s
      · exact Or.inl ⟨h,hxs⟩
      · exact Or.inr (lt_of_not_ge hxs)
  have hd:Disjoint (Ioc 0 s) (Ioi s):=Set.disjoint_left.mpr (by
    intro x hx hy;exact (not_lt_of_ge hx.2) hy)
  refine ⟨hu ▸ integrableOn_union.mpr ⟨I1,I2⟩,?_⟩
  rw [←hu,setIntegral_union hd measurableSet_Ioi I1 I2,integral_congr_ae e1,integral_congr_ae e2,
    integral_const_mul,integral_const_mul,←intervalIntegral.integral_of_le hs.le,
    screen_interval_exp (a-b) s (sub_ne_zero.mpr (ne_of_lt hab)),
    integral_exp_mul_Ioi (show -(a+b)<0 by linarith)]
  have E1:Real.exp (-a*s)*Real.exp ((a-b)*s)=Real.exp (-b*s):=by
    rw [←Real.exp_add];congr 1;ring
  have E2:Real.exp (a*s)*Real.exp (-(a+b)*s)=Real.exp (-b*s):=by
    rw [←Real.exp_add];congr 1;ring
  calc
    _=(Real.exp (-a*s)*Real.exp ((a-b)*s)-Real.exp (-a*s))/(a-b)+
       (Real.exp (a*s)*Real.exp (-(a+b)*s))/(a+b):=by
         field_simp [show a+b≠0 by linarith,show a-b≠0 by linarith]
    _=_:=by
      rw [E1,E2]
      field_simp [show a+b≠0 by linarith,show a-b≠0 by linarith,show b-a≠0 by linarith]
      ring

theorem screenSecond_integral (a b s:ℝ)(ha:0<a)(hab:a<b):
    IntegrableOn (screenSecond a b s) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),screenSecond a b s r)=Real.exp (-a*s)/(a+b):=by
  have e:screenSecond a b s=(fun r=>Real.exp (-a*s)*Real.exp (-(a+b)*r)):=funext (screenSecond_eq a b s)
  rw [e]
  refine ⟨(integrableOn_exp_mul_Ioi (show -(a+b)<0 by linarith) 0).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi (show -(a+b)<0 by linarith)]
  simp only [mul_zero,exp_zero]
  field_simp [show a+b≠0 by linarith]

def screenRadialConvolution (a b s:ℝ):ℝ :=
  ∫r in Ioi (0:ℝ),screenY b r*sinh r^2*screenAngular a r s

/-- Actual radial/angular convolution of the two screened Green kernels,
with all distances and screen parameters from the original direct proof. -/
theorem actual_screen_radial_convolution (a b s:ℝ)(ha:0<a)(hab:a<b)(hs:0<s):
    IntegrableOn (fun r:ℝ=>screenY b r*sinh r^2*screenAngular a r s) (Ioi 0) ∧
    screenRadialConvolution a b s=(screenY a s-screenY b s)/(b^2-a^2):=by
  have e:(fun r:ℝ=>screenY b r*sinh r^2*screenAngular a r s)=ᵐ[volume.restrict (Ioi 0)]
      (fun r=> (1/(2*a*sinh s))*(screenFirst a b s r-screenSecond a b s r)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [screenAngular_formula a r s ha hr hs,abs_sub_comm r s]
    unfold screenY screenFirst screenSecond
    field_simp [(sinh_pos_iff.mpr hr).ne',(sinh_pos_iff.mpr hs).ne',ha.ne']
    ring
  have h1:=screenFirst_integral a b s ha hab hs
  have h2:=screenSecond_integral a b s ha hab
  refine ⟨((h1.1.sub h2.1).const_mul (1/(2*a*sinh s))).congr e.symm,?_⟩
  rw [screenRadialConvolution,integral_congr_ae e,integral_const_mul,integral_sub h1.1 h2.1,h1.2,h2.2]
  unfold screenY
  have hne:b^2-a^2≠0:=by nlinarith
  field_simp [hne,show a+b≠0 by linarith,show b-a≠0 by linarith,ha.ne',(sinh_pos_iff.mpr hs).ne']
  ring

#print axioms screenFirst_integral
#print axioms actual_screen_radial_convolution
end
end LQG.SpinFoam.LightlikePort

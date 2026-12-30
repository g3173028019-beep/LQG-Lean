import LQG.SpinFoam.RepairGreenSourceAndRecurrence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace LQG.SpinFoam.Magnetic
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 350000

/-- Exact angular Green average in the H³ radial law of cosines.
The angular Jacobian contributes sinh u/(2 sinh r sinh s).
The resulting average is the precise Green value at the larger radius. -/
def sphericalGreenAverage(r s:ℝ):ℝ:=
  (∫u in |r-s|..(r+s),green u*sinh u)/(2*sinh r*sinh s)

lemma green_exp_product {u:ℝ}(hu:0<u):green u*sinh u=exp (-u):=by
  unfold green
  field_simp [(sinh_pos_iff.mpr hu).ne']

theorem spherical_green_average(r s:ℝ)(hr:0<r)(hs:0<s):
    sphericalGreenAverage r s=green (max r s):=by
  unfold sphericalGreenAverage
  have hb:|r-s|≤r+s:=abs_le.mpr (by constructor <;> linarith)
  have he:(∫u in |r-s|..(r+s),green u*sinh u)=(∫u in |r-s|..(r+s),exp (-u)):=by
    rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact green_exp_product (lt_of_le_of_lt (abs_nonneg _) hu.1)
  rw [he]
  have hder(u:ℝ):HasDerivAt (fun x=>-exp (-x)) (exp (-u)) u:=by
    have h1:HasDerivAt (fun x:ℝ=>exp (-x)) (-exp (-u)) u:=by
      convert ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg) using 1 <;> first | rfl | ring | simp [Function.comp_def]
    convert h1.neg using 1 <;> first | rfl | ring | simp [Pi.neg_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hder u)
    ((continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  by_cases h:r≤s
  · rw [max_eq_right h,abs_of_nonpos (by linarith : r-s≤0),green]
    have H:exp (-(r+s))=exp (-r)*exp (-s):=by rw [←exp_add];congr 1;ring
    have H':exp (-(- (r-s)))=exp r*exp (-s):=by rw [←exp_add];congr 1;ring
    rw [H,H']
    have e:exp r-exp (-r)=2*sinh r:=by rw [sinh_eq];ring
    calc
      _ = (exp r-exp (-r))*exp (-s)/(2*sinh r*sinh s):=by ring
      _ = _:=by rw [e];field_simp [(sinh_pos_iff.mpr hr).ne',(sinh_pos_iff.mpr hs).ne']
  · have h':s≤r:=le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h',abs_of_nonneg (by linarith : 0≤r-s),green]
    have H:exp (-(r+s))=exp (-r)*exp (-s):=by rw [←exp_add];congr 1;ring
    have H':exp (-(r-s))=exp (-r)*exp s:=by rw [←exp_add];congr 1;ring
    rw [H,H']
    field_simp [(sinh_pos_iff.mpr hr).ne',(sinh_pos_iff.mpr hs).ne']
    rw [sinh_eq s]
    ring

def sinhc(r:ℝ):ℝ:=Function.update (fun x:ℝ=>sinh x/x) 0 1 r

lemma sinhc_zero:sinhc 0=1:=by simp [sinhc]
lemma sinhc_mul(r:ℝ):sinh r=r*sinhc r:=by
  by_cases h:r=0
  · simp [h]
  · rw [sinhc,Function.update_of_ne h]
    field_simp

lemma sinhc_ne_zero(r:ℝ):sinhc r≠0:=by
  by_cases h:r=0
  · simp [h,sinhc_zero]
  · have hs:sinh r≠0:=Real.sinh_ne_zero.mpr h
    intro e
    exact hs (by rw [sinhc_mul,e,mul_zero])

lemma sinhc_cont:Continuous sinhc:=by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h:r=0
  · subst r
    unfold sinhc
    rw [continuousAt_update_same]
    have h:HasDerivAt sinh 1 0:=by simpa using Real.hasDerivAt_sinh 0
    simpa [Real.sinh_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h.tendsto_slope_zero
  · unfold sinhc
    -- continuity near a nonzero point agrees with the original quotient
    have he:Function.update (fun x:ℝ=>sinh x/x) 0 1=ᶠ[𝓝 r] fun x=>sinh x/x:=by
      filter_upwards [eventually_ne_nhds h] with x hx
      exact Function.update_of_ne hx _ _
    exact (continuous_sinh.continuousAt.div continuousAt_id h).congr he.symm

/-- The local difference F(s)−F(0) of the radial Green convolution on
a radial continuous physical trace f. The identity above shows that
the region r≥s contributes exactly zero to this difference. -/
def greenRadialDifference(f:ℝ→ℝ)(s:ℝ):ℝ:=
   green s*(∫r in 0..s,sinh r^2*f r) - ∫r in 0..s,greenW r*f r

def greenScaledDifference(f:ℝ→ℝ)(s:ℝ):ℝ:=
  exp (-s)/sinhc s * (∫t in 0..1,t^2*sinhc (s*t)^2*f (s*t)) -
    ∫t in 0..1,exp (-(s*t))*t*sinhc (s*t)*f (s*t)

lemma greenScaledDifference_cont(f:ℝ→ℝ)(hf:Continuous f):
    Continuous (greenScaledDifference f):=by
  unfold greenScaledDifference
  apply Continuous.sub
  · apply ((continuous_exp.comp continuous_neg).div sinhc_cont sinhc_ne_zero).mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((continuous_snd.pow 2).mul ((sinhc_cont.comp (continuous_fst.mul continuous_snd)).pow 2)).mul
      (hf.comp (continuous_fst.mul continuous_snd))
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((((continuous_exp.comp (continuous_fst.mul continuous_snd).neg).mul continuous_snd).mul
       (sinhc_cont.comp (continuous_fst.mul continuous_snd))).mul (hf.comp (continuous_fst.mul continuous_snd)))

lemma greenScaledDifference_zero(f:ℝ→ℝ):greenScaledDifference f 0= -f 0/6:=by
  unfold greenScaledDifference
  simp only [neg_zero,exp_zero,sinhc_zero,div_one,zero_mul,one_pow,mul_one,one_mul,
    intervalIntegral.integral_mul_const]
  rw [integral_pow,integral_id]
  norm_num
  ring

lemma greenRadialDifference_scaled(f:ℝ→ℝ){s:ℝ}(hs:s≠0):
    greenRadialDifference f s=s^2*greenScaledDifference f s:=by
  have h1:(∫r in 0..s,sinh r^2*f r)=s^3*(∫t in 0..1,t^2*sinhc (s*t)^2*f (s*t)):=by
    calc
      _ = s*(∫t in 0..1,sinh (s*t)^2*f (s*t)):=by
        have h:=intervalIntegral.smul_integral_comp_mul_left (f:=fun r:ℝ=>sinh r^2*f r) (a:=0) (b:=1) s
        simpa [smul_eq_mul] using h.symm
      _ = _:=by
        have hc(t:ℝ):sinh (s*t)^2*f (s*t)=s^2*(t^2*sinhc (s*t)^2*f (s*t)):=by
          rw [sinhc_mul (s*t)]
          ring
        simp_rw [hc,intervalIntegral.integral_const_mul]
        ring
  have h2:(∫r in 0..s,greenW r*f r)=s^2*(∫t in 0..1,exp (-(s*t))*t*sinhc (s*t)*f (s*t)):=by
    calc
      _ = s*(∫t in 0..1,greenW (s*t)*f (s*t)):=by
        have h:=intervalIntegral.smul_integral_comp_mul_left (f:=fun r:ℝ=>greenW r*f r) (a:=0) (b:=1) s
        simpa [smul_eq_mul] using h.symm
      _ = _:=by
        have hc(t:ℝ):greenW (s*t)*f (s*t)=s*(exp (-(s*t))*t*sinhc (s*t)*f (s*t)):=by
          unfold greenW
          rw [sinhc_mul (s*t)]
          ring
        simp_rw [hc,intervalIntegral.integral_const_mul]
        ring
  unfold greenRadialDifference greenScaledDifference green
  rw [h1,h2,sinhc_mul s]
  field_simp [hs,sinhc_ne_zero s]

/-- Genuine Green convolution radial source at the origin: without
assuming differentiability of radial f, the exact nearby second
difference has coefficient −f(0)/6. This is the normalized −f(0)/3
second directional derivative of the prior principal trace proof. -/
theorem greenRadialDifference_source(f:ℝ→ℝ)(hf:Continuous f):
    Tendsto (fun s=>greenRadialDifference f s/s^2) (𝓝[≠] (0:ℝ)) (𝓝 (-f 0/6)):=by
  have h:= (greenScaledDifference_cont f hf).continuousAt (x:=0)
  have h':Tendsto (greenScaledDifference f) (𝓝[≠] (0:ℝ)) (𝓝 (-f 0/6)):=by
    rw [←greenScaledDifference_zero f]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne:s≠0:=hs
  rw [greenRadialDifference_scaled f hne]
  field_simp [hne]

#print axioms spherical_green_average
#print axioms greenRadialDifference_source
end
end LQG.SpinFoam.Magnetic

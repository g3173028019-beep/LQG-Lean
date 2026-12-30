import LQG.Phenomenology.ThiemannFixedExtension
import LQG.Phenomenology.ThiemannQuantumPackets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # A boundary layer of the phase current at the exceptional extension
For the matched pair u±it at t=tanh(πk/2), u=cot β>0, the signed
derivative of arg U as a function of t is 2u/(u²+t²). On [0,1] its
mass tends to π at the excluded spectral threshold as β↗π/2, although
the vertical extension itself has constant phase on k>0. No point
eigenvalue of the gravitational operator is inferred from this limit. -/
namespace LQG.Phenomenology.ThiemannQuantum.PhaseCurrent
open Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def density (u t:ℝ) := 2*(u/(u^2+t^2))
def theta (u t:ℝ) := 2*arctan (t/u)

theorem actual_cot_current (u t:ℝ):
    TRDelayCore.argumentRate u t 0 1-TRDelayCore.argumentRate u (-t) 0 (-1)=density u t:=by
  rw [TRVisibility.cot_current]
  simp [TRVisibility.d,density,pow_two];ring

theorem continuous_density {u:ℝ}(U:0<u):Continuous (density u):=by
  unfold density
  exact continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun t=>by positivity))

theorem phase_derivative {u:ℝ}(U:0<u)(t:ℝ):HasDerivAt (theta u) (density u t) t:=by
  have H:=(Real.hasDerivAt_arctan (t/u)).comp t ((hasDerivAt_id t).div_const u)
  convert H.const_mul 2 using 1
  · rfl
  · unfold density;field_simp [U.ne'];ring

theorem mass (u a b:ℝ):
    (∫t in a..b,density u t)=2*(arctan (b/u)-arctan (a/u)):=by
  unfold density;rw [intervalIntegral.integral_const_mul,integral_div_sq_add_sq]

theorem mass_below {u b:ℝ}(U:0<u)(B:0<b):
    (∫t in 0..b,density u t)=π-2*arctan (u/b):=by
  rw [mass,zero_div,arctan_zero,sub_zero,show b/u=(u/b)⁻¹ by simp,arctan_inv_of_pos (div_pos U B)]
  ring

theorem mass_tail {u a b:ℝ}(U:0<u)(A:0<a)(B:0<b):
    (∫t in a..b,density u t)=2*(arctan (u/a)-arctan (u/b)):=by
  rw [mass,show b/u=(u/b)⁻¹ by simp,show a/u=(u/a)⁻¹ by simp,
    arctan_inv_of_pos (div_pos U B),arctan_inv_of_pos (div_pos U A)];ring

theorem threshold_concentration {b:ℝ}(B:0<b):
    Tendsto (fun u=>∫t in (0:ℝ)..b,density u t) (𝓝[>]0) (𝓝 π):=by
  have C:Continuous (fun u:ℝ=>π-2*arctan (u/b)):=
    continuous_const.sub (continuous_const.mul (continuous_arctan.comp (continuous_id.div_const b)))
  have W:=C.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))
  rw [ContinuousWithinAt] at W
  simp only [zero_div,arctan_zero,mul_zero,sub_zero] at W
  apply W.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  exact (mass_below U B).symm

theorem first_moment {u:ℝ}(U:u≠0):
    (∫t in (0:ℝ)..1,t*density u t)=u*(log (u^2+1)-log (u^2)):=by
  calc _ = ∫t in (0:ℝ)..1,(2*u)*(t/(u^2+t^2)):=by
            apply intervalIntegral.integral_congr;intro t _;unfold density;ring
       _ = _ :=by rw [intervalIntegral.integral_const_mul,integral_id_div_sq_add_sq U];norm_num;ring

/-- A bounded positive spectral filter with known slope at the threshold
has an explicit error bar for the zero-frequency measure limit. -/
theorem test_error {u L:ℝ}(U:0<u)(F:ℝ→ℝ)(H:Continuous F)
    (slope:∀t∈Icc (0:ℝ) 1,|F t-F 0|≤L*t):
    |(∫t in (0:ℝ)..1,F t*density u t)-π*F 0|≤
    L*(u*(log (u^2+1)-log (u^2)))+|2*arctan u*F 0|:=by
  let W:=density u
  have Wc:Continuous W:=continuous_density U
  have bound:|(∫t in (0:ℝ)..1,(F t-F 0)*W t)|≤L*(u*(log (u^2+1)-log (u^2))):=by
    calc _≤∫t in (0:ℝ)..1,|(F t-F 0)*W t|:=intervalIntegral.abs_integral_le_integral_abs zero_le_one
         _≤∫t in (0:ℝ)..1,L*(t*W t):=by
          apply intervalIntegral.integral_mono_on zero_le_one
            (((H.sub continuous_const).mul Wc).abs.intervalIntegrable _ _)
            ((continuous_const.mul (continuous_id.mul Wc)).intervalIntegrable _ _)
          intro t ht
          have P:0≤W t:=by dsimp [W,density];positivity
          rw [abs_mul,abs_of_nonneg P,←mul_assoc]
          exact mul_le_mul_of_nonneg_right (slope t ht) P
         _=_:=by rw [intervalIntegral.integral_const_mul,first_moment U.ne']
  have split:(∫t in (0:ℝ)..1,(F t-F 0)*W t)=
      (∫t in (0:ℝ)..1,F t*W t)-F 0*(π-2*arctan u):=by
    simp_rw [sub_mul];rw [intervalIntegral.integral_sub ((H.mul Wc).intervalIntegrable _ _)
      ((continuous_const.mul Wc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      mass_below U zero_lt_one,div_one]
  rw [split] at bound
  let j:=∫t in (0:ℝ)..1,F t*W t
  change |j-π*F 0|≤_
  change |j-F 0*(π-2*arctan u)|≤_ at bound
  calc _=|(j-F 0*(π-2*arctan u))+(-(2*arctan u*F 0))|:=by ring_nf
       _≤|j-F 0*(π-2*arctan u)|+|-(2*arctan u*F 0)|:=abs_add_le _ _
       _≤_:=by rw [abs_neg];exact add_le_add_right bound _

end
end LQG.Phenomenology.ThiemannQuantum.PhaseCurrent
#print axioms LQG.Phenomenology.ThiemannQuantum.PhaseCurrent.threshold_concentration
#print axioms LQG.Phenomenology.ThiemannQuantum.PhaseCurrent.test_error

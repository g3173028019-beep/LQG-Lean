import LQG.Phenomenology.SolvableClockImpulseReadouts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Transit from a microscopic volume to arbitrarily large volume
At positive scalar time the retarded row is nonnegative. Its normalized
time-integrated signal has an exact Gumbel front centered at log(4N);
this describes a causal response, not a proposed time-of-arrival POVM. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def collected (n:ℕ)(s:ℝ):ℝ:=(siteWeight n/2)*(∫t in (0:ℝ)..s,responseSite n t)
def centerTime (n:ℕ):ℝ:=log (4*((n:ℝ)+1))

theorem collected_exact (n:ℕ)(s:ℝ):collected n s=rapid s^(2*(n+1)):=by
  have H (t:ℝ):HasDerivAt (fun r=>(2/siteWeight n)*rapid r^(2*(n+1))) (responseSite n t) t:=by
    apply ((power_deriv (2*(n+1)) t).const_mul (2/siteWeight n)).congr_deriv
    rw [impulse_all_volumes];unfold profile powSlope drag
    rw [show 2*(n+1)-1=2*n+1 by omega];push_cast
    field_simp [(LQG.Phenomenology.DensityWeyl.weight_pos n).ne']
    rw [real_weight_square];ring
  have C:Continuous (responseSite n):=by
    rw [impulse_all_volumes];unfold profile
    have hh:Continuous rapid:=continuous_iff_continuousAt.mpr fun r=>(rapid_deriv r).continuousAt
    exact ((hh.pow (2*n+1)).sub (hh.pow (2*n+3))).const_mul (2*siteWeight n)
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=s) (fun r _=>H r) (C.intervalIntegrable 0 s)
  rw [collected,h,show rapid 0=0 by norm_num [rapid],zero_pow (by omega : 2*(n+1)≠0)]
  field_simp [(LQG.Phenomenology.DensityWeyl.weight_pos n).ne'];ring

theorem gumbel_front (u:ℝ):Tendsto (fun n:ℕ=>collected n (centerTime n+u)) atTop (𝓝 (exp (-exp (-u)))):=by
  let a:=exp (-u)/4
  have ha:0<a:=by dsimp [a];positivity
  have hf:Tendsto (fun n:ℕ=>((1+(-a)/(n:ℝ))^n/(1+a/(n:ℝ))^n)^2) atTop (𝓝 ((exp (-a)/exp a)^2)):=
    ((Real.tendsto_one_add_div_pow_exp (-a)).div (Real.tendsto_one_add_div_pow_exp a) (exp_pos a).ne').pow 2
  have hC:(exp (-a)/exp a)^2=exp (-exp (-u)):=by
    rw [←exp_sub,sq,←exp_add];congr 1;unfold a;ring
  rw [hC] at hf;apply (hf.comp (tendsto_add_atTop_nat 1)).congr;intro n
  have hn:0<(n:ℝ)+1:=by positivity
  have he:exp (-(centerTime n+u))=a/((n:ℝ)+1):=by
    rw [neg_add,exp_add,exp_neg,centerTime,exp_log (by positivity)];unfold a;field_simp [hn.ne']
  rw [collected_exact,rapid,he];change ((1+-a/((n+1:ℕ):ℝ))^(n+1)/(1+a/((n+1:ℕ):ℝ))^(n+1))^2=_
  push_cast;rw [←div_pow,←pow_mul];ring_nf

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.gumbel_front

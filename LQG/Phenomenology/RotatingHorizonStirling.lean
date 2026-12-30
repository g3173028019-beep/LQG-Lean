import LQG.Phenomenology.RotatingHorizonMultiplicity
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Angular-momentum-resolved large-area asymptotics: factorial normalization
Nonzero angular density changes both the exponential rate and the power of
puncture number. Keep the exact Stirling constants rather than assuming an
untracked Gaussian prefactor. -/
namespace LQG.Phenomenology.Horizon.Rotation
open Real Filter Stirling
open scoped Topology
noncomputable section

def logChoose (a b t:ℕ):ℝ:=Real.log (((a+b)*t).choose (a*t):ℝ)
def growth (a b:ℕ):ℝ:=(a+b:ℝ)*Real.log (a+b)-(a:ℝ)*Real.log a-(b:ℝ)*Real.log b
def prefactor (a b:ℕ):ℝ:=(Real.log (2*(a+b))-Real.log (2*(a:ℝ))-Real.log (2*(b:ℝ)))/2
def stir (a t:ℕ):ℝ:=Real.log (stirlingSeq (a*t))

theorem growth_binary {a b:ℕ}(ha:0<a)(hb:0<b):
   growth a b=((a:ℝ)+b)*Real.binEntropy ((a:ℝ)/(a+b)):=by
  have hne:(a:ℝ)+(b:ℝ)≠0:=by positivity
  unfold growth Real.binEntropy;rw [show 1-(a:ℝ)/(a+b)=(b:ℝ)/(a+b) by field_simp;ring,
    Real.log_inv,Real.log_inv,Real.log_div (by positivity) hne,Real.log_div (by positivity) hne]
  field_simp [hne];ring

theorem log_factorial_split {a t:ℕ}(ha:0<a)(ht:0<t):
    Real.log ((a*t).factorial:ℝ)=stir a t+(Real.log (2*(a:ℝ))+Real.log t)/2+
      (a:ℝ)*t*(Real.log a+Real.log t-1):=by
  have h:=log_stirlingSeq_formula (a*t)
  rw [Nat.cast_mul,show 2*((a:ℝ)*t)=(2*(a:ℝ))*t by ring,Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp] at h
  rw [Real.log_mul (x:=(a:ℝ)) (y:=(t:ℝ)) (by positivity) (by positivity)] at h
  rw [Real.log_mul (x:=(2:ℝ)) (y:=(a:ℝ)) (by norm_num) (by positivity)]
  unfold stir;linear_combination -h

theorem log_binom_factorials (a b t:ℕ):
    logChoose a b t=Real.log (((a+b)*t).factorial:ℝ)-Real.log ((a*t).factorial:ℝ)-Real.log ((b*t).factorial:ℝ):=by
  have h:a*t≤(a+b)*t:=Nat.mul_le_mul_right t (by omega)
  have he:=Nat.choose_mul_factorial_mul_factorial h
  rw [show (a+b)*t-a*t=b*t by rw [Nat.add_mul];omega] at he
  have he':(((a+b)*t).choose (a*t):ℝ)*((a*t).factorial:ℝ)*((b*t).factorial:ℝ)=(((a+b)*t).factorial:ℝ):=by exact_mod_cast he
  unfold logChoose;rw [←he',Real.log_mul (by positivity [Nat.choose_pos h]) (by positivity),Real.log_mul (by positivity [Nat.choose_pos h]) (by positivity)]
  ring

theorem log_binom_remainder {a b t:ℕ}(ha:0<a)(hb:0<b)(ht:0<t):
    logChoose a b t-(t:ℝ)*growth a b+Real.log t/2=
       prefactor a b+stir (a+b) t-stir a t-stir b t:=by
  rw [log_binom_factorials,log_factorial_split (a:=a+b) (by omega) ht,log_factorial_split ha ht,log_factorial_split hb ht]
  unfold prefactor growth;push_cast;ring

theorem stir_limit {a:ℕ}(ha:0<a):Tendsto (stir a) atTop (𝓝 (Real.log (Real.sqrt Real.pi))):=by
  have hn:Tendsto (fun t:ℕ=>a*t) atTop atTop:=tendsto_atTop_mono (fun t=>Nat.le_mul_of_pos_left t ha) tendsto_id
  exact (tendsto_stirlingSeq_sqrt_pi.comp hn).log (by positivity)

theorem binomial_constant {a b:ℕ}(ha:0<a)(hb:0<b):
   Tendsto (fun t:ℕ=>logChoose a b t-(t:ℝ)*growth a b+Real.log t/2) atTop
     (𝓝 (prefactor a b-Real.log (Real.sqrt Real.pi))):=by
  have hh:=((((stir_limit (a:=a+b) (by omega)).const_add (prefactor a b)).sub (stir_limit ha)).sub (stir_limit hb))
  rw [show prefactor a b+Real.log (Real.sqrt Real.pi)-Real.log (Real.sqrt Real.pi)-Real.log (Real.sqrt Real.pi)=prefactor a b-Real.log (Real.sqrt Real.pi) by ring] at hh
  apply hh.congr';filter_upwards [eventually_gt_atTop 0] with t ht;exact (log_binom_remainder ha hb ht).symm

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.binomial_constant

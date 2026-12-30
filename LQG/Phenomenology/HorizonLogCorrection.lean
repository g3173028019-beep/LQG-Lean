import LQG.Phenomenology.HorizonMacroscopicHalfSpin
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # The minus-three-halves logarithm in a precisely specified sector
The closed spin-half dimension is Catalan at k≥n. The prefactor and
constant term below are proved from the Wallis limit. They are not a
determination of the unrestricted all-spin subleading term or of what
happens for k much smaller than the wandering height of a fusion path.
-/
namespace LQG.Phenomenology.Horizon
open Real Filter
open scoped Nat Topology
noncomputable section

def normalizedCentral (n:ℕ) : ℝ:=(n.centralBinom:ℝ)*sqrt (n:ℝ)/4^n

theorem wallis_central_identity (n:ℕ) :
    (normalizedCentral n)^2= ((n:ℝ)/(2*n+1))/Real.Wallis.W n := by
  have hh:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at hh
  change n.centralBinom*n.factorial*n.factorial=(2*n).factorial at hh
  have hfact : (n.centralBinom:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ)=((2*n).factorial:ℝ):=by exact_mod_cast hh
  have hpow : (2:ℝ)^(4*n)=(4^n)^2:=by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul];congr 1;omega
  rw [normalizedCentral,Real.Wallis.W_eq_factorial_ratio,hpow,←hfact]
  push_cast
  rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp [show (4:ℝ)^n≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity,
    show (n.centralBinom:ℝ)≠0 by exact_mod_cast (Nat.centralBinom_pos n).ne',
    show 2*(n:ℝ)+1≠0 by positivity]
  <;> ring

theorem normalized_central_limit : Tendsto normalizedCentral atTop (𝓝 (1/sqrt π)) := by
  have h:=(Stirling.tendsto_self_div_two_mul_self_add_one).div Real.Wallis.tendsto_W_nhds_pi_div_two
    (show π/2≠0 by positivity [pi_pos])
  have h': Tendsto (fun n=>(normalizedCentral n)^2) atTop (𝓝 (1/π)) :=by
    simp_rw [wallis_central_identity]
    convert h using 1;congr 1;ring
  have hnon (n:ℕ):0≤normalizedCentral n:=by unfold normalizedCentral;positivity
  simpa only [sqrt_sq (hnon _),sqrt_div (by norm_num : (0:ℝ)≤1),sqrt_one] using h'.sqrt

def normalizedHalf (k:ℕ→ℕ) (n:ℕ) : ℝ:=(channels (k n) (2*n) 0:ℝ)*(n:ℝ)*sqrt (n:ℝ)/4^n

theorem normalized_half_limit (k:ℕ→ℕ) (hk:∀ᶠ n in atTop, n≤k n) :
    Tendsto (normalizedHalf k) atTop (𝓝 (1/sqrt π)) := by
  have hr : Tendsto (fun n:ℕ=>(n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1):=by
    have h0 : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop:= (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    have hsmall:=h0.const_div_atTop (1:ℝ)
    have hx := (tendsto_const_nhds (x:=(1:ℝ))).sub hsmall
    simp only [sub_zero] at hx
    apply hx.congr'
    filter_upwards with n
    change 1-1/((n:ℝ)+1)=(n:ℝ)/((n:ℝ)+1)
    field_simp;ring
  have hlim:=normalized_central_limit.mul hr
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [hk] with n hn
  have he : ((n:ℝ)+1)*(catalan n:ℝ)=(n.centralBinom:ℝ):=by exact_mod_cast succ_mul_catalan_eq_centralBinom n
  unfold normalizedHalf normalizedCentral
  rw [growing_level_catalan hn,←he]
  field_simp [show (n:ℝ)+1≠0 by positivity]
  <;> ring

theorem macroscopic_half_entropy (k:ℕ→ℕ) (hk:∀ᶠ n in atTop,n≤k n):
    Tendsto (fun n:ℕ=> log (channels (k n) (2*n) 0:ℝ)-(n:ℝ)*log 4+(3/2:ℝ)*log (n:ℝ))
      atTop (𝓝 (-log π/2)) := by
  have hx:=(normalized_half_limit k hk).log (show 1/sqrt π≠0 by positivity [pi_pos])
  rw [log_div (by norm_num) (sqrt_pos.mpr pi_pos).ne',log_one,log_sqrt pi_pos.le,zero_sub] at hx
  rw [neg_div] 
  apply hx.congr'
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hnR:0<(n:ℝ):=by exact_mod_cast hn0
  have hh:0<catalan n:=by
    by_contra! hz
    have hv:=succ_mul_catalan_eq_centralBinom n
    rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at hv
    exact (Nat.centralBinom_pos n).ne' hv.symm
  have hc:(channels (k n) (2*n) 0:ℝ)≠0:=by rw [growing_level_catalan hn];exact_mod_cast hh.ne'
  unfold normalizedHalf
  rw [log_div (by positivity [hc]) (by positivity),log_mul (mul_ne_zero hc hnR.ne') (sqrt_pos.mpr hnR).ne',
    log_mul hc hnR.ne',log_pow,log_sqrt hnR.le];ring

end
end LQG.Phenomenology.Horizon

#print axioms LQG.Phenomenology.Horizon.macroscopic_half_entropy

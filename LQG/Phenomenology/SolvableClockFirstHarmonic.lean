import LQG.Phenomenology.SolvableClockCosineModes
import LQG.Phenomenology.SolvableClockTransition

/-! # Rate of the first exponential mode of every finite-volume filter
The positive-frequency power tail samples k²=0; the orientation-symmetric
signal instead samples k²=−1. Termwise gluing of finite polynomial
filters is justified by a single uniform summable majorant for each degree. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site Real Complex Filter Set Polynomial
open scoped Topology
noncomputable section

theorem shift_bound_sum (d:ℕ):Summable (fun n:ℕ=>((n:ℝ)+1)^d*(1/2:ℝ)^n):=by
  let f:ℕ→ℝ:=fun n=>(n:ℝ)^d*(1/2:ℝ)^n
  have h:Summable f:=summable_pow_mul_geometric_of_norm_lt_one d (by norm_num : ‖(1/2:ℝ)‖<1)
  have hh:Summable (fun n:ℕ=>f (n+1)):=(summable_nat_add_iff (f:=f) 1).2 h
  apply (hh.mul_left 2).congr;intro n;dsimp [f];push_cast;rw [pow_succ];ring

theorem first_coefficient (d:ℕ)(hd:0<d):Tendsto
    (fun s:ℝ=>Real.exp s*(∑'n:ℕ,(n:ℝ)^d*(-Real.exp (-s))^n)) atTop (𝓝 (-1)):=by
  let r:=fun s:ℝ=> -Real.exp (-s)
  have hr:Tendsto r atTop (𝓝 0):=by simpa [r] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hsum:Tendsto (fun s=>∑'n:ℕ,((n:ℝ)+1)^d*(r s)^n) atTop (𝓝 1):=by
    have h:=tendsto_tsum_of_dominated_convergence (shift_bound_sum d)
      (fun n:ℕ=>(hr.pow n).const_mul (((n:ℝ)+1)^d)) (by
        filter_upwards [(hr.norm.eventually_lt_const (show ‖(0:ℝ)‖<1/2 by norm_num))] with s hs
        intro n;simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs.le _) (by positivity))
    have h0:(∑'n:ℕ,((n:ℝ)+1)^d*(0:ℝ)^n)=1:=by rw [tsum_eq_single 0 (fun n hn=>by simp [zero_pow hn])];norm_num
    simpa only [h0] using h
  apply (show - (1:ℝ)= -1 by rfl) ▸ hsum.neg.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have hr':‖r s‖<1:=by change abs (-Real.exp (-s))<1;rw [abs_neg,abs_of_pos (Real.exp_pos _)];exact Real.exp_lt_one_iff.mpr (by linarith)
  have he:Real.exp s*r s= -1:=by dsimp [r];rw [mul_neg,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [(summable_pow_mul_geometric_of_norm_lt_one d hr').tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_pow hd.ne',zero_mul,zero_add,Nat.cast_add,Nat.cast_one]
  rw [←tsum_neg,←tsum_mul_left]
  apply tsum_congr;intro n;rw [pow_succ];linear_combination -(((n:ℝ)+1)^d*(r s)^n)*(he)

theorem even_first_harmonic (m:ℕ):Tendsto (fun s=>Real.exp s*(momentAmp (2*m) s).re) atTop (𝓝 (-8*(-1:ℝ)^m)):=by
  have h:=(first_coefficient (2*m+3) (by omega)).const_mul (8*(-1:ℝ)^m)
  rw [show 8*(-1:ℝ)^m*(-1)= -8*(-1:ℝ)^m by ring] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have H:=even_q_modes m hs
  have he : (∑'n:ℕ,(n:ℂ)^(2*m+3)*(-(Real.exp (-s):ℂ))^n)=((∑'n:ℕ,(n:ℝ)^(2*m+3)*(-Real.exp (-s))^n:ℝ):ℂ):=by
    rw [Complex.ofReal_tsum];apply tsum_congr;intro n
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_neg]
  rw [he] at H
  have hh : (momentAmp (2*m) s).re=8*(-1:ℝ)^m*∑'n:ℕ,(n:ℝ)^(2*m+3)*(-Real.exp (-s))^n:=by exact_mod_cast H
  rw [hh];ring

theorem finite_cosine_tail (p:ℝ[X]):Tendsto
    (fun s:ℝ=>Real.exp s*(observed 0 (p.map Complex.ofRealHom) s).re) atTop (𝓝 (-8*p.eval (-1))):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    rw [eval_add,mul_add];apply (hp.add hq).congr;intro s
    rw [Polynomial.map_add,observed_add,Complex.add_re];ring
  | monomial n a=>
    rw [eval_monomial];have h:=(even_first_harmonic n).const_mul a
    rw [show a*(-8*(-1:ℝ)^n)= -8*(a*(-1)^n) by ring] at h
    apply h.congr;intro s
    rw [Polynomial.map_monomial,observed_monomial,zero_add]
    change _=Real.exp s*((a:ℂ)*momentAmp (2*n) s).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];ring

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.finite_cosine_tail

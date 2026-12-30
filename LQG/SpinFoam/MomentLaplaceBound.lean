import LQG.SpinFoam.WedgeLaplaceIntegral

/-! Uniform whole-half-line Laplace domination for any fixed magnetic
distance k from the north (or south) SU₂ weight. The bound grows with k;
geometric polar estimates, not this fixed-k domination, handle the bulk. -/
namespace LQG.SpinFoam.Laplace
open Real Complex MeasureTheory Set
noncomputable section
def momentMajor(k:ℕ)(y:ℝ):ℝ:=(2*((k:ℝ)+2))^(k+2)/(1+y)^2

theorem moment_major_integrable(k:ℕ):IntegrableOn (momentMajor k) (Ioi 0):=by
  have I:=(LightlikePort.radial_integral 0).1.const_mul ((2*((k:ℝ)+2))^(k+2))
  change Integrable (fun y:ℝ=>(2*((k:ℝ)+2))^(k+2)/(1+y)^2) (volume.restrict (Ioi 0))
  simpa [div_eq_mul_inv] using I

theorem all_moment_major {a:ℝ}(ha:0<a)(γ:ℝ)(k:ℕ){n:ℕ}(hn:2*(k+2)≤n){y:ℝ}(hy:0<y):
  ‖(y:ℂ)^k*reduced a γ n (y/n)‖ ≤ momentMajor k y:=by
  let L:ℝ:=2*((k:ℝ)+2);let t:=y/(n:ℝ)
  have lp:0<L:=by dsimp [L];positivity
  have lg:1≤L:=by dsimp [L];linarith [Nat.cast_nonneg (α:=ℝ) k]
  have N:L≤(n:ℝ):=by dsimp [L];exact_mod_cast hn
  have np:0<(n:ℝ):=lt_of_lt_of_le lp N;have ht:0≤t:=div_nonneg hy.le np.le
  have h1:0<1+t:=by linarith
  have h2:0<1+a*t:=by positivity
  have aq:0≤Real.log (1+a*t):=Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg ha.le ht))
  have B:=one_add_mul_self_le_rpow_one_add (by linarith : -1≤t) (show 1≤(n:ℝ)/L from (one_le_div lp).mpr N)
  have scale:(n:ℝ)/L*t=y/L:=by dsimp [t];field_simp
  rw [scale] at B
  have goalPow: (1+y/L)^(k+2) ≤ Real.exp ((n:ℝ)*Real.log (1+t)/2):=by
    have H:=pow_le_pow_left₀ (show 0≤1+y/L by positivity) B (k+2)
    rw [←Real.rpow_mul_natCast h1.le,Real.rpow_def_of_pos h1] at H
    convert H using 2
    dsimp [L];push_cast;field_simp <;>ring
  have ex:Real.exp ((n:ℝ)*(-(Real.log (1+t)+Real.log (1+a*t))/2))≤((1+y/L)^(k+2))⁻¹:=by
    apply le_trans _ (inv_anti₀ (by positivity) goalPow)
    rw [←Real.exp_neg];apply Real.exp_le_exp.mpr;nlinarith [mul_nonneg np.le aq]
  have wa:|amp a t| ≤ 1:=by
    rw [amp,abs_of_pos (inv_pos.mpr (mul_pos h1 h2)),inv_le_one₀ (mul_pos h1 h2)]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (mul_nonneg ha.le ht))
  have z:‖reduced a γ n t‖ ≤ ((1+y/L)^(k+2))⁻¹:=by
    calc _ = Real.exp ((n:ℝ)*(-(Real.log (1+t)+Real.log (1+a*t))/2))*|amp a t|:=by
           simp [reduced,phase,norm_mul,Complex.norm_exp,Complex.mul_re]
         _ ≤ _ :=(mul_le_of_le_one_right (Real.exp_pos _).le wa).trans ex
  have num:y^k*(1+y)^2 ≤ (L+y)^(k+2):=by
    rw [pow_add];apply mul_le_mul _ _ (sq_nonneg _) (pow_nonneg (by linarith) _)
    · exact pow_le_pow_left₀ hy.le (by linarith) _
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hy.le]
  apply (mul_le_mul_of_nonneg_left z (pow_nonneg hy.le _)).trans
  change y^k*((1+y/L)^(k+2))⁻¹ ≤ L^(k+2)/(1+y)^2
  rw [show 1+y/L=(L+y)/L by field_simp,div_pow,inv_div,mul_div_assoc']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H:=mul_le_mul_of_nonneg_right num (pow_nonneg lp.le (k+2));nlinarith

#print axioms all_moment_major
end
end LQG.SpinFoam.Laplace

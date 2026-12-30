import LQG.Phenomenology.CubicalBoundaryLayer
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Sharp nonuniformity of the absolute meridian residual
Along every fixed meridian link the unscaled residual tends to zero
as n=2j tends to infinity. It does not tend locally uniformly to zero
near the identity in SU(2). Across unit meridians and all spins its
sharp upper bound is 4/e, approached by the small-link family. These
statements refer to the specified representative and regulator convention.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph Filter Real
open scoped Topology
noncomputable section

def residualAt (Fx Fy:SU2) (m:ℕ) (h:SU2):ℂ:=
  fullZ 1 (rawThree (m+1) (m+1) (m+1) Fx Fy) (testTriple h)

theorem fixed_meridian (Fx Fy:SU2) (a b:ℝ) (hu:a^2+b^2=1):
    Tendsto (fun m=>residualAt Fx Fy m (meridian a b hu)) atTop (𝓝 0):=by
  by_cases hb:b=0
  · subst b;simp only [residualAt,meridian_divergence _ _ _ (Nat.succ_pos _),Complex.ofReal_zero,zero_pow (by decide : 2≠0),mul_zero]
    exact tendsto_const_nhds
  have hlt:|a|<1:=abs_lt.mpr (by constructor <;> nlinarith [sq_pos_of_ne_zero hb,sq_nonneg (a+1),sq_nonneg (a-1)])
  have hx:=(tendsto_self_mul_const_pow_of_abs_lt_one hlt).comp (tendsto_add_atTop_nat 1)
  have hc:Tendsto (fun m:ℕ=>(((m+1:ℕ):ℂ)*(a:ℂ)^(m+1))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero,Complex.ofReal_natCast]
      using (Complex.continuous_ofReal.tendsto 0).comp hx
  have hh:=hc.const_mul (-2*Complex.I*(b:ℂ)^2)
  rw [mul_zero] at hh;apply hh.congr;intro m
  rw [residualAt,meridian_divergence _ _ _ (by omega)];ring

theorem not_locally_uniform (Fx Fy:SU2):¬TendstoLocallyUniformly (residualAt Fx Fy) (fun _=>0) atTop:=by
  intro hu
  have h:=hu.tendsto_comp (x:=(1:SU2)) continuousAt_const smallLink_limit
  have he:=tendsto_nhds_unique (nonuniform_flux_limit Fx Fy) h
  change -(4:ℂ)*Complex.I*(Real.exp (-1):ℂ)=0 at he
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast (exp_pos (-1)).ne') he

theorem exponential_peak (x:ℝ):x*exp (-x)≤exp (-1):=by
  calc
    _≤exp (x-1)*exp (-x):=mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (x-1)]) (exp_pos _).le
    _=_:=by rw [←exp_add];congr 1;ring

theorem meridian_bound (Fx Fy:SU2) (m:ℕ) (a b:ℝ) (hu:a^2+b^2=1):
    ‖residualAt Fx Fy m (meridian a b hu)‖≤4*exp (-1):=by
  let n:=m+1;let r:=|a|
  have hn:0<(n:ℝ):=by dsimp [n];positivity
  have hB:0≤1-r^2:=by dsimp [r];rw [sq_abs];nlinarith [sq_nonneg b]
  have he:‖residualAt Fx Fy m (meridian a b hu)‖=2*(n:ℝ)*r^n*(1-r^2):=by
    rw [residualAt,meridian_divergence _ _ _ (by omega)]
    simp only [one_mul,norm_mul,norm_neg,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖=(2:ℝ) by norm_num,mul_one,Complex.norm_natCast, sq_abs,n,r]
    push_cast;rw [show b^2=1-a^2 by linarith]
  rw [he]
  by_cases hz:r=0
  · simp only [hz,zero_pow (show n≠0 by dsimp [n];omega),mul_zero,zero_mul];positivity
  have hr:0<r:=lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
  let x:=-(n:ℝ)*log r
  have hp:r^n=exp (-x):=by dsimp [x];rw [neg_mul,neg_neg,exp_natCast_mul,exp_log hr]
  have hb:1-r^2≤ -2*log r:=by
    have h:=log_le_sub_one_of_pos (sq_pos_of_pos hr)
    rw [log_pow] at h;norm_num at h;linarith
  have hmul:=mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*(n:ℝ)*r^n)
  calc
    _≤2*(n:ℝ)*r^n*(-2*log r):=hmul
    _=4*(x*exp (-x)):=by rw [←hp];dsimp [x];ring
    _≤_:=mul_le_mul_of_nonneg_left (exponential_peak x) (by norm_num)

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.not_locally_uniform
#print axioms LQG.Phenomenology.CubicalReduction.meridian_bound

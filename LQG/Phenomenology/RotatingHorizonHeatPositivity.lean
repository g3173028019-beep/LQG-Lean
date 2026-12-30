import LQG.Phenomenology.RotatingHorizonDiffusionLimit
import LQG.Phenomenology.HorizonLargeLevelPressure

/-! # A strictly nonzero interior heat profile with a quantitative lower bound
For τπ²≥2 the first physical Fourier mode beats all sign-changing higher
modes uniformly over 0<y<1. This suffices to take the logarithm of the
joint finite-level angular count in this range, without assuming the
positive heat-equation maximum principle or termwise positivity. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon LQG.Phenomenology.Horizon.Diffusion
open Real Filter Set
open scoped Topology
noncomputable section

def heatTerm (τ y:ℝ)(d:ℕ):ℝ:=alpha d*sin (y*alpha d)*exp (-τ*alpha d^2)

theorem quad_le_four (d:ℕ):((d:ℝ)+1)^2≤(4:ℝ)^d:=by
  induction d with
  | zero=>norm_num
  | succ d ih=>rw [pow_succ (4:ℝ) d,Nat.cast_succ];nlinarith only [ih,sq_nonneg (d:ℝ),show 0≤(d:ℝ) by positivity]

theorem gaussian_decay {τ:ℝ}(hτ:2≤τ*π^2)(d:ℕ):
    -(τ*(((d:ℝ)+1)*π)^2)≤ -τ*π^2+(-6)*(d:ℝ):=by
  have hd:(3:ℝ)*d≤((d:ℝ)+1)^2-1:=by
    cases d with
    | zero=>norm_num
    | succ d=>push_cast;nlinarith only [sq_nonneg (d:ℝ),show 0≤(d:ℝ) by positivity]
  have hn:0≤((d:ℝ)+1)^2-1:=by nlinarith only [sq_nonneg (d:ℝ),show 0≤(d:ℝ) by positivity]
  nlinarith only [mul_le_mul_of_nonneg_right hτ hn,hd]

theorem geom_six:4*exp (-6)≤(1/4:ℝ):=by
  have h:4≤exp 3:=by linarith only [Real.add_one_le_exp (3:ℝ)]
  have h':(16:ℝ)≤exp 6:=by rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add];nlinarith only [mul_self_le_mul_self (by norm_num:(0:ℝ)≤4) h]
  rw [Real.exp_neg,←div_eq_mul_inv];exact (div_le_div_iff₀ (exp_pos _) (by norm_num)).mpr (by linarith only [h'])

theorem term_bound {τ y:ℝ}(h₀:0<y)(h₁:y<1)(d:ℕ):
    ‖heatTerm τ y d‖≤π*sin (y*π)*(((d:ℝ)+1)^2*exp (-τ*alpha d^2)):=by
  have hp:0<sin (y*π):=sin_pos_of_pos_of_lt_pi (mul_pos h₀ pi_pos) (by linarith only [mul_lt_mul_of_pos_right h₁ pi_pos])
  have hs:=AllSpin.sin_nat_bound (y*π) (d+1);rw [Nat.cast_add_one,abs_of_pos hp] at hs
  have hab:|sin (y*alpha d)|≤((d:ℝ)+1)*sin (y*π):=by
    rw [show y*alpha d=((d:ℝ)+1)*(y*π) by unfold alpha;ring];exact hs
  have hx:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (alpha_pos d).le) (exp_pos (-τ*alpha d^2)).le
  unfold heatTerm;rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (alpha_pos d),abs_of_pos (exp_pos _)]
  apply hx.trans_eq
  change (((d:ℝ)+1)*π*(((d:ℝ)+1)*sin (y*π)))*exp _=_;ring

theorem profile_power (d:ℕ):((d:ℝ)+1)^2*exp (-6)^d≤(1/4:ℝ)^d:=by
  calc
    _≤(4:ℝ)^d*exp (-6)^d:=mul_le_mul_of_nonneg_right (quad_le_four d) (pow_nonneg (exp_pos _).le _)
    _=(4*exp (-6))^d:=(mul_pow ..).symm
    _≤_:=pow_le_pow_left₀ (mul_nonneg (by norm_num) (exp_pos _).le) geom_six _

theorem mode_decay {τ:ℝ}(hτ:2≤τ*π^2)(d:ℕ):
    ((d:ℝ)+1)^2*exp (-τ*alpha d^2)≤exp (-τ*π^2)*(1/4:ℝ)^d:=by
  have he:=gaussian_decay hτ d
  have hex:=Real.exp_le_exp.mpr he;rw [Real.exp_add,show (-6:ℝ)*(d:ℝ)=(d:ℝ)*(-6) by ring,Real.exp_natCast_mul] at hex
  have hex':exp (-τ*alpha d^2)≤exp (-τ*π^2)*exp (-6)^d:=by simpa only [alpha,neg_mul] using hex
  calc
    _≤((d:ℝ)+1)^2*(exp (-τ*π^2)*exp (-6)^d):=mul_le_mul_of_nonneg_left hex' (sq_nonneg _)
    _=exp (-τ*π^2)*(((d:ℝ)+1)^2*exp (-6)^d):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (profile_power d) (exp_pos _).le

theorem mode_geom {τ y:ℝ}(hτ:2≤τ*π^2)(h₀:0<y)(h₁:y<1)(d:ℕ):
    ‖heatTerm τ y d‖≤heatTerm τ y 0*(1/4:ℝ)^d:=by
  have hs:0<sin (y*π):=sin_pos_of_pos_of_lt_pi (mul_pos h₀ pi_pos) (by linarith only [mul_lt_mul_of_pos_right h₁ pi_pos])
  have h:=(term_bound (τ:=τ) h₀ h₁ d).trans (mul_le_mul_of_nonneg_left (mode_decay hτ d) (mul_pos pi_pos hs).le)
  simpa only [heatTerm,alpha,Nat.cast_zero,zero_add,one_mul,mul_assoc] using h

theorem loggable_heat {τ y:ℝ}(hτ:2≤τ*π^2)(h₀:0<y)(h₁:y<1):0<heatLine τ y:=by
  let A:=heatTerm τ y 0
  have ha:0<A:=by
    dsimp [A,heatTerm,alpha];simp only [Nat.cast_zero,zero_add,one_mul]
    exact mul_pos (mul_pos pi_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_lt_mul_of_pos_right h₁ pi_pos]))) (exp_pos _)
  have hg:=summable_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)
  have hsum:Summable (heatTerm τ y):=Summable.of_norm_bounded (hg.mul_left A) (mode_geom hτ h₀ h₁)
  have H (d:ℕ):‖heatTerm τ y (d+1)‖≤(A/4)*(1/4:ℝ)^d:=by
    apply (mode_geom hτ h₀ h₁ (d+1)).trans;rw [pow_succ];dsimp only [A];apply le_of_eq;ring
  have hn:Summable (fun d:ℕ=>‖heatTerm τ y (d+1)‖):=(hg.mul_left (A/4)).of_nonneg_of_le (fun _=>norm_nonneg _) H
  have ht:‖∑'d:ℕ,heatTerm τ y (d+1)‖≤A/3:=by
    apply (norm_tsum_le_tsum_norm hn).trans
    apply (hn.tsum_le_tsum H (hg.mul_left (A/4))).trans
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num <;> linarith
  have hsplit:=hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  change 0<4*∑'d:ℕ,heatTerm τ y d;rw [←hsplit]
  change 0<4*(A+∑'d:ℕ,heatTerm τ y (d+1))
  rw [Real.norm_eq_abs,abs_le] at ht;linarith [ht.1]

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.loggable_heat

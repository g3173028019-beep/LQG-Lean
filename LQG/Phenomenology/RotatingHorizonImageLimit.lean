import LQG.Phenomenology.RotatingHorizonAngularTail

/-! # Finite angular-momentum displacement at macroscopic polarization
Placing the CS level only L units above the exterior charge changes
multiplicities already at order one. Adjacent angular sectors form a
local geometric sequence with ratio a/(a+c), not one, for doubled
polarization ct in (2a+c)t half-spin punctures. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

def openDim (a c t d:ℕ):ℝ:=ordinary (2*(a*t)+c*t) (c*t+2*d)
def ratioAt (a c:ℕ):ℝ:=(a:ℝ)/(a+c)

theorem open_positive (a c t:ℕ):0<openDim a c t 0:=by
  unfold openDim;simp only [Nat.mul_zero,Nat.add_zero];rw [ballot_factor];positivity [Nat.choose_pos (by omega : a*t≤2*(a*t)+c*t)]

theorem affine_fraction (a b c d:ℝ)(hc:c≠0):
    Tendsto (fun t:ℕ=>(a*t+b)/(c*t+d)) atTop (𝓝 (a/c)):=by
  have h₀:Tendsto (fun t:ℕ=>1/(t:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have hh:=((h₀.const_mul b).const_add a).div ((h₀.const_mul d).const_add c) (by simpa using hc)
  simp only [mul_zero,add_zero] at hh
  apply hh.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have ht':(t:ℝ)≠0:=by positivity
  change (a+b*(1/t))/(c+d*(1/t))=_
  rw [show a+b*(1/(t:ℝ))=(a*t+b)/t by field_simp,show c+d*(1/(t:ℝ))=(c*t+d)/t by field_simp,div_div_div_cancel_right₀ ht']

theorem local_ratio {a c:ℕ}(ha:0<a)(hc:0<c)(d:ℕ):
    Tendsto (fun t:ℕ=>weightRatio (a*t-d) (c*t+2*d)) atTop (𝓝 (ratioAt a c)):=by
  have h₁:=affine_fraction (a:ℝ) (-(d:ℝ)) ((a:ℝ)+c) ((d:ℝ)+2) (by positivity)
  have h₂:=((affine_fraction 0 2 (c:ℝ) (2*d+1) (by positivity)).const_add 1)
  simp only [zero_mul,zero_add,zero_div,add_zero] at h₂
  have hlim:=h₁.mul h₂;rw [mul_one] at hlim
  apply hlim.congr';filter_upwards [eventually_ge_atTop d] with t ht
  have hdt:d≤a*t:=ht.trans (Nat.le_mul_of_pos_left t ha)
  unfold weightRatio;rw [Nat.cast_sub hdt];push_cast;congr 1 <;> ring_nf

theorem step_open {a c d t:ℕ}(hd:d≤a*t):
    openDim a c t (d+1)=openDim a c t d*weightRatio (a*t-d) (c*t+2*d):=by
  unfold openDim
  have H:=next_spin (a*t-d) (c*t+2*d)
  rw [show 2*(a*t-d)+(c*t+2*d)=2*(a*t)+c*t by omega,show c*t+2*d+2=c*t+2*(d+1) by omega] at H;exact H

theorem finite_image_limit {a c:ℕ}(ha:0<a)(hc:0<c)(d:ℕ):
    Tendsto (fun t:ℕ=>openDim a c t d/openDim a c t 0) atTop (𝓝 (ratioAt a c^d)):=by
  induction d with
  | zero=>simpa [div_self (open_positive a c _).ne'] using (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ)))
  | succ d ih=>
    rw [pow_succ];apply (ih.mul (local_ratio ha hc d)).congr'
    filter_upwards [eventually_ge_atTop d] with t ht
    rw [step_open (ht.trans (Nat.le_mul_of_pos_left t ha))];ring

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.finite_image_limit

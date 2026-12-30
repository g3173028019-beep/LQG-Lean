import LQG.Phenomenology.RotatingHorizonImageLimit

/-! # Finite-level response when external angular charge is near saturation
A doubled angular charge ct at integer CS level k=ct+L with fixed L
does not recover the untruncated normalization merely because k→∞.
At nonzero macroscopic polarization, its exact relative multiplicity
converges to 1−[a/(a+c)]^(L+1). The proof controls every unbounded
second image; this is not a few-state extrapolation. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

theorem ratio_interval {a c:ℕ}(ha:0<a)(hc:0<c):0<ratioAt a c ∧ ratioAt a c<1:=by
  unfold ratioAt;constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr;linarith [show (0:ℝ)<c by positivity]

theorem receding_image {a c:ℕ}(ha:0<a)(hc:0<c){d:ℕ→ℕ}(hd:Tendsto d atTop atTop):
    Tendsto (fun t:ℕ=>openDim a c t (d t)/openDim a c t 0) atTop (𝓝 0):=by
  let b:ℝ:=(1+ratioAt a c)/2
  have hr:=ratio_interval ha hc
  have hb:ratioAt a c<b ∧ b<1:=by dsimp [b];constructor <;> linarith [hr.2]
  have hq:Tendsto (fun t:ℕ=>weightRatio (a*t) (c*t)) atTop (𝓝 (ratioAt a c)):=by simpa using local_ratio ha hc 0
  have hp:=(tendsto_pow_atTop_nhds_zero_of_lt_one (hr.1.trans hb.1).le hb.2).comp hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hp
  · filter_upwards [] with t;unfold openDim;positivity
  · filter_upwards [hq.eventually_lt_const hb.1] with t ht
    apply (le_trans ?_ (pow_le_pow_left₀ (ratio_nonnegative ..) ht.le (d t)))
    apply (div_le_iff₀ (open_positive a c t)).mpr
    simpa [openDim,mul_comm (weightRatio (a*t) (c*t) ^ d t)] using angular_tail (a*t) (c*t) (d t)

theorem finite_level_bracket (a c L t:ℕ)(hk:1≤c*t+L):
    let m:=a*t
    let j:=c*t
    let u:=openDim a c t 0
    let f:ℝ:=states (j+L) (2*m+j) j
    1-openDim a c t (L+1)/u≤f/u ∧ f/u≤1-openDim a c t (L+1)/u+openDim a c t (c*t+L+2)/u:=by
  dsimp only
  have H:=images (c*t+L) (2*(a*t)+c*t) (c*t) (by omega)
  rw [←exact_channels hk (by omega),show reflected (c*t+L) (c*t)=c*t+2*(L+1) by unfold reflected;omega,
    show translated (c*t+L) (c*t)=c*t+2*(c*t+L+2) by unfold translated;omega] at H
  have hl:openDim a c t 0≤(states (c*t+L) (2*(a*t)+c*t) (c*t):ℝ)+openDim a c t (L+1):=by
    unfold openDim;simp only [Nat.mul_zero,Nat.add_zero];exact_mod_cast H.1
  have hu:(states (c*t+L) (2*(a*t)+c*t) (c*t):ℝ)+openDim a c t (L+1)≤openDim a c t 0+openDim a c t (c*t+L+2):=by
    unfold openDim;simp only [Nat.mul_zero,Nat.add_zero];exact_mod_cast H.2
  have hb:=open_positive a c t
  have hl':=div_le_div_of_nonneg_right hl hb.le;have hu':=div_le_div_of_nonneg_right hu hb.le
  rw [div_self hb.ne',add_div] at hl';rw [add_div,add_div,div_self hb.ne'] at hu';constructor <;> linarith

theorem level_wall_response {a c:ℕ}(ha:0<a)(hc:0<c)(L:ℕ):
    Tendsto (fun t:ℕ=>(states (c*t+L) ((2*a+c)*t) (c*t):ℝ)/openDim a c t 0) atTop
      (𝓝 (1-ratioAt a c^(L+1))):=by
  have hf:=(tendsto_const_nhds (x:=(1:ℝ))).sub (finite_image_limit ha hc (L+1))
  have ho:=receding_image ha hc (d:=fun t=>c*t+L+2) (tendsto_atTop_mono (fun t=>by change t≤c*t+L+2;have:=Nat.le_mul_of_pos_left t hc;omega) tendsto_id)
  have hu:=hf.add ho;rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hu
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    simpa [Nat.add_mul,Nat.mul_assoc] using (finite_level_bracket a c L t (by have:=Nat.mul_pos hc ht;omega)).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    simpa [Nat.add_mul,Nat.mul_assoc] using (finite_level_bracket a c L t (by have:=Nat.mul_pos hc ht;omega)).2

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.level_wall_response

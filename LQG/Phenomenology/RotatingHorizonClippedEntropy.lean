import LQG.Phenomenology.RotatingHorizonLevelWall
import LQG.Phenomenology.RotatingHorizonEntropy

/-! # Rotating entropy at an active finite level, constant term included
For fixed nonzero polarization the wall changes the order-one entropy,
but not the extensive coefficient or the −1/2 logarithm. If its margin
above 2J itself tends to infinity, even sublinearly, the ordinary
uncut constant is recovered. These are statements about the actual
integer-level spin-half intertwiner ensemble, not analytic continuation. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

def extensiveConstant (a c:ℕ):ℝ:=prefactor a (a+c)-Real.log (Real.sqrt Real.pi)+Real.log ((c:ℝ)/((a:ℝ)+c))

theorem unbounded_reserve {a c:ℕ}(ha:0<a)(hc:0<c){L:ℕ→ℕ}(hL:Tendsto L atTop atTop):
    Tendsto (fun t:ℕ=>(states (c*t+L t) ((2*a+c)*t) (c*t):ℝ)/openDim a c t 0) atTop (𝓝 1):=by
  have hp:=receding_image ha hc (d:=fun t=>L t+1) (tendsto_atTop_mono (fun _=>by omega) hL)
  have hm:=receding_image ha hc (d:=fun t=>c*t+L t+2) (tendsto_atTop_mono (fun _=>by omega) hL)
  have lo:=(tendsto_const_nhds (x:=(1:ℝ))).sub hp;have hi:=lo.add hm
  simp only [sub_zero,add_zero] at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    simpa [Nat.add_mul,Nat.mul_assoc] using (finite_level_bracket a c (L t) t (by have:=Nat.mul_pos hc ht;omega)).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    simpa [Nat.add_mul,Nat.mul_assoc] using (finite_level_bracket a c (L t) t (by have:=Nat.mul_pos hc ht;omega)).2

theorem open_log_limit {a c:ℕ}(ha:0<a)(hc:0<c):
    Tendsto (fun t:ℕ=>Real.log (openDim a c t 0)-(t:ℝ)*growth a (a+c)+Real.log t/2) atTop (𝓝 (extensiveConstant a c)):=by
  have H:=macroscopic_rotation ha hc (fun t=>(a+c)*t) (Eventually.of_forall (fun _=>le_rfl))
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have hk:1≤(a+c)*t:=Nat.mul_pos (by omega) ht
  have hj:c*t≤(a+c)*t:=Nat.mul_le_mul_right _ (by omega)
  have hh:(2*a+c)*t+c*t<2*((a+c)*t+1):=by rw [show (2*a+c)*t+c*t=2*((a+c)*t) by ring];omega
  rw [exact_channels hk hj,cutoff_invisible hh]
  unfold openDim;simp only [Nat.mul_zero,Nat.add_zero,Nat.add_mul,Nat.mul_assoc]

theorem entropy_from_relative {a c:ℕ}(ha:0<a)(hc:0<c)(k:ℕ→ℕ){r:ℝ}(hr:0<r)
    (H:Tendsto (fun t:ℕ=>(states (k t) ((2*a+c)*t) (c*t):ℝ)/openDim a c t 0) atTop (𝓝 r)):
    Tendsto (fun t:ℕ=>Real.log (states (k t) ((2*a+c)*t) (c*t):ℝ)-(t:ℝ)*growth a (a+c)+Real.log t/2)
    atTop (𝓝 (extensiveConstant a c+Real.log r)):=by
  apply ((open_log_limit ha hc).add (H.log hr.ne')).congr'
  filter_upwards [H.eventually_const_lt hr] with t hp
  change 0<(states (k t) ((2*a+c)*t) (c*t):ℝ)/openDim a c t 0 at hp
  have hn:=pos_of_mul_pos_left (show (0:ℝ)<(states (k t) ((2*a+c)*t) (c*t):ℝ)*(openDim a c t 0)⁻¹ by simpa only [div_eq_mul_inv] using hp) (inv_nonneg.mpr (open_positive a c t).le)
  change _+Real.log ((states (k t) ((2*a+c)*t) (c*t):ℝ)/openDim a c t 0)=_
  rw [Real.log_div hn.ne' (open_positive a c t).ne'];ring

theorem clipped_entropy {a c:ℕ}(ha:0<a)(hc:0<c)(L:ℕ):
    Tendsto (fun t:ℕ=>Real.log (states (c*t+L) ((2*a+c)*t) (c*t):ℝ)-(t:ℝ)*growth a (a+c)+Real.log t/2)
      atTop (𝓝 (extensiveConstant a c+Real.log (1-ratioAt a c^(L+1)))):=by
  have h:=ratio_interval ha hc
  exact entropy_from_relative ha hc _ (sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (by omega))) (level_wall_response ha hc L)

theorem reserve_entropy {a c:ℕ}(ha:0<a)(hc:0<c){L:ℕ→ℕ}(hL:Tendsto L atTop atTop):
    Tendsto (fun t:ℕ=>Real.log (states (c*t+L t) ((2*a+c)*t) (c*t):ℝ)-(t:ℝ)*growth a (a+c)+Real.log t/2)
      atTop (𝓝 (extensiveConstant a c)):=by
  simpa using entropy_from_relative ha hc _ zero_lt_one (unbounded_reserve ha hc hL)

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.clipped_entropy
#print axioms LQG.Phenomenology.Horizon.Rotation.reserve_entropy

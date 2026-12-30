import LQG.Phenomenology.RotatingHorizonStirling

/-! # Rotating horizon at fixed nonzero angular momentum per unit area
n=(2a+c)t labeled spin-half area punctures and doubled spin 2J=ct,
with a,c positive integers; allow any integer-level schedule above the
actual threshold (a+c)t. In the physical integer-J convention one can
take c even or restrict to even t. The complete logarithmic prefactor
is for this real-level one-colour ensemble only. -/
namespace LQG.Phenomenology.Horizon.Rotation
open Real Filter
open scoped Topology
noncomputable section

def angularFraction (a c t:ℕ):ℝ:=((c:ℝ)*t+1)/(((a:ℝ)+c)*t+1)

theorem angular_fraction_limit {a c:ℕ}(h:0<a+c):
    Tendsto (angularFraction a c) atTop (𝓝 ((c:ℝ)/((a:ℝ)+c))):=by
  have h₀:Tendsto (fun t:ℕ=>1/(t:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have hh:=((h₀.const_add (c:ℝ)).div (h₀.const_add ((a:ℝ)+c)) (by simp only [add_zero];exact_mod_cast h.ne'))
  simp only [add_zero] at hh;apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  change ((c:ℝ)+1/t)/((a:ℝ)+c+1/t)=_
  unfold angularFraction;field_simp

theorem rotating_log_exact {k a c t:ℕ}(hk:1≤k)(hwall:(a+c)*t≤k):
    Real.log (states k ((2*a+c)*t) (c*t):ℝ)=logChoose a (a+c) t+Real.log (angularFraction a c t):=by
  have hwall':a*t+c*t≤k:=by simpa [Nat.add_mul] using hwall
  have he:=finite_level_count hk hwall';rw [show 2*(a*t)+c*t=(2*a+c)*t by ring] at he
  rw [he];unfold logChoose angularFraction
  rw [show (a+(a+c))*t=(2*a+c)*t by ring]
  have hbin:0<(((2*a+c)*t).choose (a*t):ℝ):=by exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_right t (by omega : a≤2*a+c))
  rw [←Real.log_mul hbin.ne' (by positivity)]
  congr 1;push_cast;congr 1 <;> ring

theorem macroscopic_rotation {a c:ℕ}(ha:0<a)(hc:0<c)(k:ℕ→ℕ)
    (hwall:∀ᶠt in atTop,(a+c)*t≤k t):
    Tendsto (fun t:ℕ=>Real.log (states (k t) ((2*a+c)*t) (c*t):ℝ)-(t:ℝ)*growth a (a+c)+Real.log t/2) atTop
      (𝓝 (prefactor a (a+c)-Real.log (Real.sqrt Real.pi)+Real.log ((c:ℝ)/((a:ℝ)+c)))):=by
  have hr:=(angular_fraction_limit (a:=a) (c:=c) (by omega)).log (by positivity)
  apply ((binomial_constant ha (show 0<a+c by omega)).add hr).congr'
  filter_upwards [hwall,eventually_gt_atTop (0:ℕ)] with t hw ht
  have hkt:1≤k t:=le_trans (Nat.mul_pos (by omega) ht) hw
  rw [rotating_log_exact hkt hw];ring

theorem angular_entropy_loss {a c:ℕ}(ha:0<a)(hc:0<c):
    growth a (a+c)<(2*(a:ℝ)+c)*Real.log 2:=by
  rw [growth_binary ha (by omega)];push_cast
  rw [show 2*(a:ℝ)+c=(a:ℝ)+(a+c) by ring]
  apply mul_lt_mul_of_pos_left (binEntropy_lt_log_two.mpr ?_) (by positivity)
  intro h;have hx:(a:ℝ)=2⁻¹*((a:ℝ)+(a+c)):= (div_eq_iff (by positivity)).mp h
  have hcp:(0:ℝ)<c:=by exact_mod_cast hc
  linarith

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.macroscopic_rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.angular_entropy_loss

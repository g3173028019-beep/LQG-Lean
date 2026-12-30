import LQG.Phenomenology.SolvableClockPulseProbability

/-! # A preparation-dependent threshold for measurable logarithmic volume moments
The threshold is derived from a strictly positive limit of the true normalized
lattice probabilities. No universal positive volume moment is restored. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site Real Filter Set
open scoped Topology
noncomputable section

theorem moment_from_local_tail {P:ℕ→ℝ}(pn:∀n,0≤P n){K:ℝ}(k:ℕ)(hk:0<K)
    (h:Tendsto (fun n=>count n*centerTime n^k*P n) atTop (𝓝 K))(q:ℝ):
    Summable (fun n=>centerTime n^q*P n) ↔ q<(k:ℝ)-1:=by
  let S(n:ℕ):ℝ:=count n*centerTime n^k*P n
  have H:Tendsto S atTop (𝓝 K):=h
  have F(n:ℕ):logWeight (q-(k:ℝ)) n*S n=centerTime n^q*P n:=by
    change (count n)⁻¹*centerTime n^(q-(k:ℝ))*(count n*centerTime n^k*P n)=_
    rw [rpow_sub (center_positive n),rpow_natCast];field_simp [(count_pos n).ne',(center_positive n).ne']
  have HL:=H.eventually_const_lt (show K/2<K by linarith)
  have HU:=H.eventually_lt_const (show K<2*K by linarith)
  have I:Summable (fun n=>centerTime n^q*P n) ↔ Summable (fun n:ℕ=>logWeight (q-k) n):=by
    constructor
    · intro Z;apply (Z.mul_left (2/K)).of_norm_bounded_eventually_nat
      filter_upwards [HL] with n hn
      have hw:=log_weight_pos (q-k) (Nat.cast_nonneg n)
      have h2:1≤2/K*S n:=by rw [div_mul_eq_mul_div,le_div_iff₀ hk];linarith
      rw [Real.norm_eq_abs,abs_of_pos hw,←F]
      calc _≤logWeight (q-k) n*(2/K*S n):=le_mul_of_one_le_right hw.le h2
           _=_:=by ring
    · intro Z;apply (Z.mul_left (2*K)).of_norm_bounded_eventually_nat
      filter_upwards [HU] with n hn
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg (center_positive n).le _) (pn n)),←F]
      calc _≤logWeight (q-k) n*(2*K):=mul_le_mul_of_nonneg_left hn.le (log_weight_pos _ (Nat.cast_nonneg n)).le
           _=_:=by ring
  rw [I,discrete_log_test];constructor <;> intro H <;> linarith

theorem coherent_log_threshold {T s:ℝ}(ht:T≠0)(hs:s≠0)(q:ℝ):
    Summable (fun n=>centerTime n^q*pulseProb T s n) ↔ q<9:=by
  have K:0<9216*s^2*T^4/(π^2*normFactor T):=by positivity [normFactor_pos ht,pi_pos,sq_pos_of_ne_zero hs,pow_pos (sq_pos_of_ne_zero ht) 2]
  have H:=moment_from_local_tail (P:=pulseProb T s) (fun n=>sq_nonneg _) 10 K (normalized_pulse_born T s) q
  norm_num at H;exact H

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.coherent_log_threshold

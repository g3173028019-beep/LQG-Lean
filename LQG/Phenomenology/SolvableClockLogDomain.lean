import LQG.Phenomenology.SolvableClockLogMomentTest

/-! # Exact sharp domain threshold for the evolved microscopic physical ket
Initially all volume moments exist. At every nonzero scalar time not even the
fifth logarithmic moment is finite, whereas every real power strictly below
five is summable. This is stronger than simply losing all positive algebraic
volume moments. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site Real Filter Set
open scoped Topology
noncomputable section

def scaledProb(s:ℝ)(n:ℕ):ℝ:=count n*centerTime n^6*volumeProb s n
def logarithmicMoment (s q:ℝ):Prop:=Summable fun n=>centerTime n^q*volumeProb s n

theorem moment_factor (s q:ℝ)(n:ℕ):
    logWeight (q-6) n*scaledProb s n=centerTime n^q*volumeProb s n:=by
  change (count n)⁻¹*centerTime n^(q-6)*(count n*centerTime n^6*volumeProb s n)=_
  rw [rpow_sub (center_positive n),show centerTime n^(6:ℝ)=centerTime n^6 from rpow_natCast _ 6]
  field_simp [(count_pos n).ne',(center_positive n).ne']

theorem sharp_log_domain {s:ℝ}(hs:s≠0)(q:ℝ):logarithmicMoment s q ↔ q<5:=by
  let K:=64*s^2/π^2
  have hk:0<K:=by unfold K;positivity [sq_pos_of_ne_zero hs,pi_pos]
  have H:Tendsto (scaledProb s) atTop (𝓝 K):=bare_volume_born_tail s
  have HL:=H.eventually_const_lt (show K/2<K by linarith)
  have HU:=H.eventually_lt_const (show K<2*K by linarith)
  have I:logarithmicMoment s q ↔ Summable (fun n:ℕ=>logWeight (q-6) n):=by
    constructor
    · intro Z;unfold logarithmicMoment at Z
      apply (Z.mul_left (2/K)).of_norm_bounded_eventually_nat
      filter_upwards [HL] with n hn
      have hw:=log_weight_pos (q-6) (Nat.cast_nonneg n)
      have h2:1≤2/K*scaledProb s n:=by rw [div_mul_eq_mul_div,le_div_iff₀ hk];linarith
      rw [Real.norm_eq_abs,abs_of_pos hw,←moment_factor]
      calc _≤logWeight (q-6) n*(2/K*scaledProb s n):=le_mul_of_one_le_right hw.le h2
           _=_:=by ring
    · intro Z;unfold logarithmicMoment
      apply (Z.mul_left (2*K)).of_norm_bounded_eventually_nat
      filter_upwards [HU] with n hn
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg (center_positive n).le _) (show 0≤volumeProb s n from sq_nonneg _)),←moment_factor]
      calc _≤logWeight (q-6) n*(2*K):=mul_le_mul_of_nonneg_left hn.le (log_weight_pos _ (Nat.cast_nonneg n)).le
           _=_:=by ring
  rw [I,discrete_log_test];constructor <;> intro h <;> linarith

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.sharp_log_domain

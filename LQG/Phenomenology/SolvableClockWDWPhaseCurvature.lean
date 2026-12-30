import LQG.Phenomenology.SolvableClockWDWEulerPhase

/-! # Strict group-delay curvature in log momentum
The observed bound of Kamiński–Pawłowski, eq. (60), follows in this solvable
sector by comparison with a rational telescoping series, without numerical
sampling. The strict deficit already appears at the first summand. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open Real Set Finset
noncomputable section

private def gain (k:ℝ)(i:ℕ):ℝ:=2*((i:ℝ)+1)*k^2/(((i:ℝ)+1)^2+k^2)^2
private def remain (k:ℝ)(i:ℕ):ℝ:=k^2/(k^2+(i:ℝ)*((i:ℝ)+1))

private theorem telescope_cell {k:ℝ}(hk:0<k)(i:ℕ):
    0<gain k i ∧ gain k i<remain k i-remain k (i+1):=by
  have a:0<k^2+(i:ℝ)*((i:ℝ)+1):=by positivity
  have b:0<k^2+((i:ℝ)+1)*(((i:ℝ)+1)+1):=by positivity
  have h:0<((i:ℝ)+1)^2+k^2:=by positivity
  have q:0<2*((i:ℝ)+1)*k^2:=by positivity
  have E:remain k i-remain k (i+1)=2*((i:ℝ)+1)*k^2/
      ((k^2+(i:ℝ)*((i:ℝ)+1))*(k^2+((i:ℝ)+1)*(((i:ℝ)+1)+1))):=by
    unfold remain;push_cast;field_simp [a.ne',b.ne'];ring
  constructor
  · unfold gain;positivity
  · rw [E,gain];apply div_lt_div_of_pos_left q (mul_pos a b)
    nlinarith only [show 0<((i:ℝ)+1)^2 by positivity]

private theorem partial_gain {k:ℝ}(hk:0<k)(s n:ℕ):
    ∑ i∈range n,gain k (i+s)≤remain k s-remain k (n+s):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ]
    have e:=(telescope_cell hk (n+s)).2
    rw [show n+1+s=n+s+1 by omega]
    linarith

private theorem gain_parts {k:ℝ}(hk:0<k)(s n:ℕ):∑i∈range n,gain k (i+s)≤remain k s:=by
  have h:=partial_gain hk s n
  have t:0≤remain k (n+s):=by unfold remain;positivity
  linarith

theorem strict_log_phase_curvature {k:ℝ}(hk:0<k): -1<k*chirpPhase k ∧ k*chirpPhase k<0:=by
  have h0:Summable (gain k):=summable_of_sum_range_le (fun i=>(telescope_cell hk i).1.le)
    (c:=remain k 0) (fun n=>by simpa using gain_parts hk 0 n)
  have s0:0<∑'i,gain k i:=(telescope_cell hk 0).1.trans_le (h0.le_tsum 0 fun i _=>(telescope_cell hk i).1.le)
  have s1:∑'i:ℕ,gain k (i+1)≤remain k 1:=
    ((summable_nat_add_iff 1).mpr h0).tsum_le_of_sum_range_le (gain_parts hk 1)
  have total:=h0.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at total
  have e:=(telescope_cell hk 0).2
  have one:remain k 0=1:=by simp [remain,hk.ne']
  rw [one] at e
  have s2:(∑'i,gain k i)<1:=by linarith
  have rel(i:ℕ):gain k i=(-k)*chirp i k:=by
    change 2*((i:ℝ)+1)*k^2/(((i:ℝ)+1)^2+k^2)^2=(-k)*(-(2*((i:ℝ)+1)*k)/(((i:ℝ)+1)^2+k^2)^2)
    ring
  have E:(∑'i,gain k i)=(-k)*chirpPhase k:=by simp_rw [rel];rw [tsum_mul_left,chirpPhase]
  rw [E] at s0 s2;constructor <;> linarith

/-- Changing momentum by a factor can shift the WDW group delay by no
more than its logarithm, globally, not only in the large-k limit. -/
theorem delay_lipschitz_log (x y:ℝ):
    |delayPhase (Real.exp x)-delayPhase (Real.exp y)|≤|x-y|:=by
  have h(t:ℝ):HasDerivAt (fun u=>delayPhase (Real.exp u)) (chirpPhase (Real.exp t)*Real.exp t) t:=
    (delayPhase_deriv _).comp t (Real.hasDerivAt_exp _)
  have b(t:ℝ):‖chirpPhase (Real.exp t)*Real.exp t‖≤(1:ℝ):=by
    rw [Real.norm_eq_abs,mul_comm,abs_le]
    have e:=strict_log_phase_curvature (Real.exp_pos t)
    exact ⟨e.1.le,by linarith [e.2]⟩
  have g:LipschitzWith 1 (fun u=>delayPhase (Real.exp u)):=by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t=>(h t).differentiableAt)
    intro t;rw [(h t).deriv];exact_mod_cast b t
  simpa [Real.dist_eq] using g.dist_le_mul x y

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.strict_log_phase_curvature
#print axioms LQG.Phenomenology.ClockReturn.WDW.delay_lipschitz_log

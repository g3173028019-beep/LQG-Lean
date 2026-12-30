import LQG.Phenomenology.SolvableClockSeparatedStates

/-! # Uniform density control, not just small density at chosen times
The exact square root form gives a positive detector amplitude; widely
separated copies have at most one significant contribution at any one
time, including times between the packets. Destructive interference is
not assumed: the estimate is the triangle inequality in Hilbert space. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Real Complex Filter Set Finset
open scoped Topology
noncomputable section

def pulseReadout (V:PhysicalClock)(t:ℝ):ℝ:=‖diffusionOp (V.evolve t (eye 0))‖

theorem pulse_le_one (V:PhysicalClock)(t:ℝ):pulseReadout V t≤1:=
  (diffusion_contracts _).trans_eq (((V.evolve t).norm_map (eye 0)).trans (initial_unit 0))

theorem pulse_fades (V:PhysicalClock){η:ℝ}(hη:0<η):∃R:ℝ,0<R ∧ ∀t,R≤|t|→pulseReadout V t≤η:=by
  have H:=density_at_infinity V (eye 0) (initial_unit 0)
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at H
  obtain ⟨a,ha⟩:=eventually_atBot.mp (H.1.eventually_lt_const (sq_pos_of_pos hη))
  obtain ⟨b,hb⟩:=eventually_atTop.mp (H.2.eventually_lt_const (sq_pos_of_pos hη))
  refine ⟨|a|+|b|+1,by positivity,?_⟩;intro t ht
  have hd:clockDensity V (eye 0) t<η^2:=by
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h] at ht;exact hb _ (by linarith [le_abs_self b,abs_nonneg a])
    · rw [abs_of_neg h] at ht;exact ha _ (by linarith [neg_le_abs a,abs_nonneg b])
  rw [clockDensity,mean_as_square] at hd
  exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp hd |>.le

private theorem cannot_double {i j:ℕ}{R T s:ℝ}(hij:i<j)(hR:0<R)(hT:2*R≤T)
    (hi:|s+(i:ℝ)*T|<R)(hj:|s+(j:ℝ)*T|<R):False:=by
  have hr:(i:ℝ)+1≤(j:ℝ):=by exact_mod_cast hij
  have hdist:T≤((j:ℝ)-(i:ℝ))*T:=by nlinarith [mul_nonneg (show 0≤(j:ℝ)-i-1 by linarith) (show 0≤T by linarith)]
  linarith [(abs_lt.mp hi).1,(abs_lt.mp hj).2]

theorem pulse_uniform {V:PhysicalClock}(hg:ClockGroup V){M:ℕ}(hM:0<M){R T:ℝ}(hR:0<R)(hT:2*R≤T)
    (tail:∀t,R≤|t|→pulseReadout V t≤1/(M:ℝ))(s:ℝ):
    ‖diffusionOp (V.evolve s (separated V M T))‖≤2:=by
  have hmass:0<(M:ℝ):=by exact_mod_cast hM
  have he:diffusionOp (V.evolve s (separated V M T))=∑j∈range M,diffusionOp (V.evolve (s+(j:ℝ)*T) (eye 0)):=by
    simp only [separated,map_sum];apply sum_congr rfl;intro j _;rw [hg]
  rw [he];apply (norm_sum_le _ _).trans
  change ∑j∈range M,pulseReadout V (s+(j:ℝ)*T)≤2
  by_cases h:∃j∈range M,|s+(j:ℝ)*T|<R
  · obtain ⟨k,hk,hnear⟩:=h
    have bounds (j:ℕ)(_hj:j∈range M):pulseReadout V (s+(j:ℝ)*T)≤(if j=k then (1:ℝ) else 0)+1/(M:ℝ):=by
      by_cases eq:j=k
      · rw [ite_eq_left eq];linarith [pulse_le_one V (s+(j:ℝ)*T),one_div_pos.mpr hmass]
      · rw [ite_eq_right eq,zero_add];apply tail;by_contra! hjn
        rcases lt_or_gt_of_ne eq with hl|hr
        · exact cannot_double hl hR hT hjn hnear
        · exact cannot_double hr hR hT hnear hjn
    apply (sum_le_sum bounds).trans
    rw [sum_add_distrib];simp [hk,hmass.ne'];norm_num
  · have bounds (j:ℕ)(hj:j∈range M):pulseReadout V (s+(j:ℝ)*T)≤1/(M:ℝ):=tail _ (le_of_not_gt (fun hn=>h ⟨j,hj,hn⟩))
    apply (sum_le_sum bounds).trans;simp [hmass.ne']

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.pulse_uniform

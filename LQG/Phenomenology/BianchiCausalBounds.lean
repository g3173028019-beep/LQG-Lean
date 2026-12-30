import LQG.Phenomenology.BianchiKillingOptics

/-! # Incoming and outgoing bounds for every freely falling causal probe
Asymptotic directional scale factors can shrink along a Kasner axis.
The strict index range controls all conserved-momentum combinations;
past completeness is not inferred by assuming every aᵢ stays bounded below. -/
namespace LQG.Phenomenology.AxisOptics
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.CanonicalLife LQG.Phenomenology.StiffCharge Real Set Filter Finset
open scoped Topology BigOperators Interval
noncomputable section

def probeBound (m:ℝ)(k:Fin 3→ℝ):ℝ:=1+sqrt (m^2+∑i,(k i)^2)

theorem probe_pos (m:ℝ)(k:Fin 3→ℝ):0<probeBound m k:=by unfold probeBound;positivity

theorem flight_envelope {m:ℝ}{k:Fin 3→ℝ}{f:Fin 3→ℝ→ℝ}{t b:ℝ}(h1:1≤b)
    (hh:∀i,inverseScale (f i) t≤b):flight m k f t≤b*probeBound m k:=by
  have hb:0≤b:=by linarith
  have hs:flightSq m k f t≤b^2*(m^2+∑i,(k i)^2):=by
    unfold flightSq;rw [mul_add,mul_sum]
    apply add_le_add
    · nlinarith [mul_nonneg (sq_nonneg m) (show 0≤b^2-1 by nlinarith)]
    · apply sum_le_sum;intro i _
      rw [mul_pow,mul_comm (b^2)];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (hh i) 2) (sq_nonneg _)
  calc flight m k f t ≤ sqrt (b^2*(m^2+∑i,(k i)^2)) :=sqrt_le_sqrt hs
       _ = b*sqrt (m^2+∑i,(k i)^2) :=by rw [sqrt_mul (sq_nonneg b),sqrt_sq hb]
       _ ≤ _ :=by unfold probeBound;gcongr;linarith

theorem past_scale_bound {f:ℝ→ℝ}{r:ℝ}(hr: -1<r)
   (h:Tendsto (fun t:ℝ=>f t/log (-t)) atBot (𝓝 r)):
   ∀ᶠ t:ℝ in atBot,inverseScale f t≤ -t:=by
  filter_upwards [h.eventually_const_lt hr,eventually_lt_atBot (-1:ℝ)] with t ht h1
  have h0:0< -t:=by linarith
  have hl:0<log (-t):=Real.log_pos (by linarith)
  have hv:= (lt_div_iff₀ hl).mp ht
  change rexp (-f t)≤ -t
  rw [←Real.exp_log h0];exact Real.exp_le_exp.mpr (by linarith)

theorem two_scale_bounds {m:ℝ}{k:Fin 3→ℝ}{f:Fin 3→ℝ→ℝ}{q:Fin 3→ℝ}
    (hlog:∀i,Tendsto (fun t:ℝ=>f i t/log (-t)) atBot (𝓝 (q i)))
    (hq:∀i,-1<q i)(hfuture:∀i,Tendsto (inverseScale (f i)) atTop (𝓝 0)):
    (∀ᶠ t:ℝ in atBot,flight m k f t≤(-t)*probeBound m k) ∧
    (∀ᶠ t:ℝ in atTop,flight m k f t≤probeBound m k):=by
  have h1:∀ᶠ t:ℝ in atBot,∀i,inverseScale (f i) t≤ -t:=Filter.eventually_all.mpr (fun i=>past_scale_bound (hq i) (hlog i))
  have h2:∀ᶠ t:ℝ in atTop,∀i,inverseScale (f i) t≤1:=Filter.eventually_all.mpr (fun i=>((hfuture i).eventually_lt_const zero_lt_one).mono fun t h=>h.le)
  constructor
  · filter_upwards [h1,eventually_le_atBot (-1:ℝ)] with t hh ht
    exact flight_envelope (by linarith) hh
  · filter_upwards [h2] with t hh
    simpa using (flight_envelope (m:=m) (k:=k) (le_refl _) hh)

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.two_scale_bounds

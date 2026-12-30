import LQG.Phenomenology.SolvableClockWDWRadiationTightness

/-! # Unit logarithmic volume velocity in probability for every physical state
This is the distribution of the original discrete volume measurement at a
late clock, not a one-time WDW assertion or a claim about sample paths. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.QuantumDensity Real Filter Set
open scoped Topology
noncomputable section

def offSpeed(τ η:ℝ):Set ℕ:={n | η < |centerTime n/τ-1| }

theorem keep_inclusion {S T:Set ℕ}(h:S⊆T)(v:Hilb):‖keepSites S v‖≤‖keepSites T v‖:=by
  apply lp.norm_mono (by norm_num)
  intro k;by_cases m:k∈S
  · simp [keep_at,m,h m]
  · simp [keep_at,m]

theorem all_states_unit_velocity (g:Spe)(past:Bool){η:ℝ}(hη:0<η):
    Tendsto (fun τ:ℝ=>‖keepSites (offSpeed τ η) (siteTape (endTime past τ) g)‖^2) atTop (𝓝 0):=by
  have A:Tendsto (fun τ:ℝ=>‖keepSites (offSpeed τ η) (siteTape (endTime past τ) g)‖) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr;intro ε hε
    obtain ⟨R,hR,H⟩:=all_states_tight g past hε
    filter_upwards [H,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (R/η),eventually_ge_atTop (Real.log 4+R)] with τ hτ ht hb hL
    have hRT:R≤η*τ:=by have := (div_le_iff₀ hη).mp hb;linarith only [this, mul_comm τ η]
    have hsel:offSpeed τ η⊆((binNodes τ (-R) R:Set ℕ)ᶜ):=by
      intro n hbad hn
      have m:=(in_sharp_bin (show -R≤R by linarith) (show Real.log 4≤ -R+τ by linarith) n).mp hn
      have h1:|centerTime n-τ|≤R:=abs_le.mpr ⟨m.1.le,m.2⟩
      have h2:|centerTime n/τ-1|≤η:=by
        rw [show centerTime n/τ-1=(centerTime n-τ)/τ by field_simp [ht.ne'],abs_div,abs_of_pos ht,div_le_iff₀ ht]
        exact h1.trans hRT
      exact (not_lt_of_ge h2) hbad
    rw [Real.dist_0_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (keep_inclusion hsel _).trans_lt hτ
  simpa using A.pow 2

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.all_states_unit_velocity

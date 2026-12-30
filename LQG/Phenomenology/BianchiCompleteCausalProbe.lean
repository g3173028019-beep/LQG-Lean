import LQG.Phenomenology.BianchiAffineClock

/-! # Proper-time endpoints versus the affine endpoints of light and matter
On the small-shear branch with a nonzero massless source, each nontrivial
causal test geodesic has an affine clock ranging over **all** reals, not
just a globally defined cosmic time. Its past optical travel distance
along each separate axis is also unbounded, unlike the future horizon. -/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 LQG.Phenomenology.AxisOptics Real Set Filter
open scoped Topology Interval
noncomputable section

def metricF (u:ℝ→Vec)(i:Fin 3)(t:ℝ):ℝ:=logScale (u t) i

theorem basin_complete_clock (M:Model)(hg:M.γ=19/80){p:ℝ}(hp:p≠0)
    (u z:ℝ→Vec)(h:∀t,CanonicalAt M (energy p) u z t)(t₀:ℝ)
    (hl:plusPhase M<phaseMean M (u t₀) (z t₀))(hr:phaseMean M (u t₀) (z t₀)<0)
    (ha:classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ)
    (m:ℝ)(k:Fin 3→ℝ)(hz:active m k):
    let a:=affineClock (flight m k (metricF u))
    StrictMono a ∧ Function.Bijective a ∧ Tendsto a atBot atBot ∧ Tendsto a atTop atTop:=by
  have hlog:=(kasner_to_future M hg hp u z h t₀ hl hr ha).2
  obtain ⟨_,hb,_⟩:=future_deSitter M hg hp u z h t₀ ((plus_root_data M).1.trans hl) hr ha
  let H:=fun i t=>phaseH M (u t) (z t) i
  have hi n:Tendsto (H n) atTop (𝓝 (asymptoticH M)):=by
    rw [asymptoticH,←one_div,←signed_deSitter_hubble]
    exact hubble_limit M (hb n) (hb (axisSucc n)) (hb (axisSucc (axisSucc n)))
  have d (i:Fin 3)(t:ℝ):HasDerivAt (metricF u i) (H i t) t:=scale_derivative (h t) i
  have B:=two_scale_bounds (m:=m) (k:=k) (f:=metricF u) (fun i=>(hlog i).1)
    (fun i=>by linarith [(kasner_range M hp (z t₀) i).1])
    (fun i=>(inverse_facts (hpos M) (d i) (hi i)).2)
  exact affine_entire (continuous_iff_continuousAt.mpr fun t=>(temporal_force hz _ _ d t).continuousAt)
    (fun t=>sqrt_pos.mpr (flight_sq_positive hz _ t)) (probe_pos m k) B.1 B.2

/-- Infinite incoming comoving light range: −∫ᵗ₀ dt/aᵢ(t)→+∞ toward the past. -/
theorem basin_no_axial_particle_horizon (M:Model)(hg:M.γ=19/80){p:ℝ}(hp:p≠0)
    (u z:ℝ→Vec)(h:∀t,CanonicalAt M (energy p) u z t)(t₀:ℝ)
    (hl:plusPhase M<phaseMean M (u t₀) (z t₀))(hr:phaseMean M (u t₀) (z t₀)<0)
    (ha:classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ)(i:Fin 3):
    Tendsto (fun t=>-(∫ r in (0:ℝ)..t, inverseScale (metricF u i) r)) atBot atTop:=by
  let f:=metricF u i
  have hc:Continuous f:=continuous_iff_continuousAt.mpr fun t=>(scale_derivative (h t) i).continuousAt
  have hl' := ((kasner_to_future M hg hp u z h t₀ hl hr ha).2 i).1
  have hb:∀ᶠ t:ℝ in atBot,rexp (f t)≤(-t)*1:=by
    filter_upwards [hl'.eventually_lt_const (kasner_range M hp (z t₀) i).2,eventually_lt_atBot (-1:ℝ)] with t h₁ h₂
    rw [mul_one,←Real.exp_log (show 0< -t by linarith)]
    apply Real.exp_le_exp.mpr
    have hp':0<log (-t):=Real.log_pos (by linarith)
    simpa only [f, metricF, one_mul] using ((div_lt_iff₀ hp').mp h₁).le
  have hA:=tendsto_neg_atBot_atTop.comp (past_affine (Real.continuous_exp.comp hc) (fun t=>exp_pos _) zero_lt_one hb)
  simpa only [affineClock,Function.comp_def,inverseScale,Real.exp_neg] using hA

end
end LQG.Phenomenology.CanonicalLife
#print axioms LQG.Phenomenology.CanonicalLife.basin_complete_clock
#print axioms LQG.Phenomenology.CanonicalLife.basin_no_axial_particle_horizon

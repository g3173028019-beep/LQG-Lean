import LQG.Phenomenology.BianchiOpticalShear

/-! # Measured event-horizon shape sourced by the mLQC-I charges
Gan et al., arXiv:2604.08912v2 (2026), §§II–III: the independently
verified low-shear, nonzero-stiff-matter de Sitter basin. The null-ray
horizon integral is evaluated on the resulting *actual* effective orbit.
The first relative anisotropy feels the integrated horizon, not merely an
instantaneous inverse direction-dependent expansion rate. -/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 LQG.Phenomenology.AxisOptics Real Set Filter
open scoped Topology
noncomputable section

def futureRadius (u:ℝ→Vec)(i:Fin 3):ℝ→ℝ:=radius (fun t=>logScale (u t) i)
def asymptoticH (M:Model):ℝ:=(M.lam*A M)⁻¹

theorem hpos (M:Model):0<asymptoticH M:=by unfold asymptoticH;positivity [M.lam_pos,A_pos M]

theorem basin_horizon_memory (M:Model)(hg:M.γ=19/80){p:ℝ}(hp:p≠0)
    (u z:ℝ→Vec)(h:∀t,CanonicalAt M (energy p) u z t)(t₀:ℝ)
    (hl:plusPhase M<phaseMean M (u t₀) (z t₀))(hr:phaseMean M (u t₀) (z t₀)<0)
    (ha:classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ)(i:Fin 3):
    Tendsto (futureRadius u i) atTop (𝓝 (M.lam*A M)) ∧
    Tendsto (fun t=>chartVolume (u t)*(futureRadius u i t-futureRadius u (axisSucc i) t)) atTop
      (𝓝 (-((z t₀ i-z t₀ (axisSucc i))*attenuation M/M.γ)/(4*(asymptoticH M)^2))):=by
  obtain ⟨hv,hb,_⟩:=future_deSitter M hg hp u z h t₀ ((plus_root_data M).1.trans hl) hr ha
  let H:=fun i t=>phaseH M (u t) (z t) i
  have hi n:Tendsto (H n) atTop (𝓝 (asymptoticH M)):=by
    rw [asymptoticH,←one_div,←signed_deSitter_hubble]
    exact hubble_limit M (hb n) (hb (axisSucc n)) (hb (axisSucc (axisSucc n)))
  have he:Tendsto (fun t=>logVRate M (u t) (z t)) atTop (𝓝 (3*asymptoticH M)):=by
    have he':=((hi 0).add (hi 1)).add (hi 2)
    rw [show asymptoticH M+asymptoticH M+asymptoticH M=3*asymptoticH M by ring] at he'
    exact he'.congr fun t=>phase_sum ..
  have gap:=scaled_gap_limit M (hb i) (hb (axisSucc i)) (hb (axisSucc (axisSucc i)))
    (charge_gap_normalized M u z h t₀ i (axisSucc i))
  rw [deSitter_slope,show M.lam*(z t₀ i-z t₀ (axisSucc i))*(attenuation M/(M.γ*M.lam))=
      (z t₀ i-z t₀ (axisSucc i))*attenuation M/M.γ by field_simp [M.γ_pos.ne',M.lam_pos.ne']] at gap
  have dr l t:=scale_derivative (h t) l
  constructor
  · simpa only [futureRadius,asymptoticH,inv_inv] using metric_horizon (hpos M) (dr i) (hi i)
  · apply differential_horizons (hpos M) (dr i) (dr (axisSucc i)) (hi i) (hi _) (fun t=>exp_pos _) hv
        (fun t=>volume_along (h t).u0 (h t).u1 (h t).u2) he
    simpa only [phaseH,cycle_three,chartVolume] using gap

end
end LQG.Phenomenology.CanonicalLife
#print axioms LQG.Phenomenology.CanonicalLife.basin_horizon_memory

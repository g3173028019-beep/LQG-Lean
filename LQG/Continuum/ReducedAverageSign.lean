import LQG.Continuum.ExplicitSectorSign
/-! For a growing physical four-torus the microscopic average sign,
including its unfavorable parity, is reduced to the integrated mass of
the 20 odd orthogonal labels. This is a partition-function identity in
the limit; the 20 labels are not assumed equiprobable. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.CenterResidue
theorem volume_growth_weaker (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)^2*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0):=by
  apply squeeze_zero' _ _ hV
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hlog:0≤log (m:ℝ):=log_nonneg (by exact_mod_cast hm)
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hlog:0≤log (m:ℝ):=log_nonneg (by exact_mod_cast hm)
    have hv:=sites_ge_one (L m)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((volumeSites (L m):ℝ)-1)]) hlog) (by positivity)

theorem average_sign_reduction {t:ℝ} (ht:t∈band) (hn:eta t≠0) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)^2*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>signAverage (L m) t m-(1+(cutoffPhase t m-1)*validOddMass (L m) t m)) atTop (𝓝 0):=by
  have hw:=volume_growth_weaker L hV
  have h1:=(any_size_sector_limit ht hn L hw).2
  have ho:=joint_vortex_closure ht L hw
  have hf:=joint_flux_selection ht L hV
  have hb:Tendsto (fun m:ℕ=>2*openFraction (L m) t m+2*forbiddenMass (L m) t m) atTop (𝓝 0):=by
    simpa using (ho.const_mul 2).add (hf.const_mul 2)
  let delta:=fun m:ℕ=>signedSectorMean (L m) t m-(1+(cutoffPhase t m-1)*validOddMass (L m) t m)
  have h2:Tendsto delta atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero,Real.norm_eq_abs] using squeeze_zero'
      (Eventually.of_forall (fun m:ℕ=>abs_nonneg (delta m)))
      ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>odd_mass_error (l:=L m) ht hm) hb
  convert h1.add h2 using 1
  · funext m;dsimp [delta];ring
  · simp
#print axioms average_sign_reduction
end LQG.Continuum.Sheet.Twist

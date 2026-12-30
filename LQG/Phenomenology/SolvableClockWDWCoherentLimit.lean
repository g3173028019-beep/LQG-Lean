import LQG.Phenomenology.SolvableClockWDWCoherentRays

/-! # Strong convergence of complex measured amplitudes on the radiation core
Pointwise convergence alone is insufficient for interference probabilities.
Use a bounded midpoint integrand dominated by the *limiting* packet and
the parallelogram identity to control the full squared amplitude error. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Spectral Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem coherent_core {f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):
    Tendsto (fun τ:ℝ=>movingRead past τ (P.physical.toLp f)) atTop (𝓝 (limitingWave P past)):=by
  let g:=P.physical.toLp f
  let W:=limitingWave P past
  let E(τ:ℝ):RadiationSpace:=movingRead past τ g
  let w:=waveform past f
  let u(τ:ℝ):ℝ→ℂ:=fiberWave τ (siteTape (endTime past τ) g)
  let M:=‖g‖^2
  have Wm:MemLp w 2 volume:=wave_mem P past
  have Wae:(W:ℝ→ℂ)=ᵐ[volume]w:=Wm.coeFn_toLp
  have Eae(τ:ℝ):(E τ:ℝ→ℂ)=ᵐ[volume]u τ:=(fiber_mem _ _).coeFn_toLp
  have wm:Integrable (fun x=>‖w x‖^2):=(memLp_two_iff_integrable_sq_norm Wm.aestronglyMeasurable).mp Wm
  have wm4:Integrable (fun x=>4*‖w x‖^2):=wm.const_mul 4
  let A(τ x:ℝ):ℝ:=min (‖u τ x+w x‖^2) (4*‖w x‖^2)
  have am(τ:ℝ):AEStronglyMeasurable (A τ) volume:=by
    have v:=Wm.aestronglyMeasurable
    exact (((((fiber_meas τ (siteTape (endTime past τ) g)).aestronglyMeasurable.add v).norm.pow 2).aemeasurable).min wm4.aemeasurable).aestronglyMeasurable
  have aI:Tendsto (fun τ=>∫x:ℝ,A τ x) atTop (𝓝 (4*M)):=by
    have T:=tendsto_integral_filter_of_dominated_convergence (l:=(atTop:Filter ℝ)) (F:=A) (f:=fun x=>4*‖w x‖^2) (fun x=>4*‖w x‖^2)
      (Eventually.of_forall am) (Eventually.of_forall fun τ=>Eventually.of_forall fun x=>by
        change ‖min (‖u τ x+w x‖^2) (4*‖w x‖^2)‖≤_
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by positivity))];exact min_le_right _ _)
      wm4 (Eventually.of_forall fun x=>by
        have Q:=((coherent_front P past x).add_const (w x)).norm.pow 2
        change Tendsto (fun τ=>‖u τ x+w x‖^2) atTop (𝓝 (‖w x+w x‖^2)) at Q
        rw [show ‖w x+w x‖^2=4*‖w x‖^2 by rw [←two_smul ℝ,norm_smul];norm_num;ring] at Q
        have m:=Q.min (tendsto_const_nhds (x:=4*‖w x‖^2))
        rw [min_self] at m;exact m)
    rw [integral_const_mul] at T
    have mass:(∫x:ℝ,‖w x‖^2)=M:=by simp_rw [w,waveform_sq];exact density_mass P past
    rwa [mass] at T
  have bound(τ:ℝ):(∫x:ℝ,A τ x)≤‖E τ+W‖^2:=by
    have i:Integrable (A τ):=wm4.mono' (am τ) (Eventually.of_forall fun x=>by
      change ‖min (‖u τ x+w x‖^2) (4*‖w x‖^2)‖≤_
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by positivity))];exact min_le_right _ _)
    rw [←hilbert_mass]
    have b:=Lp.memLp (E τ+W)
    apply integral_mono_ae i ((memLp_two_iff_integrable_sq_norm b.aestronglyMeasurable).mp b)
    filter_upwards [Lp.coeFn_add (E τ) W,Eae τ,Wae] with x h1 h2 h3
    rw [h1];change A τ x≤‖E τ x+W x‖^2;rw [h2,h3];exact min_le_left _ _
  have sqT:Tendsto (fun τ:ℝ=>‖E τ-W‖^2) atTop (𝓝 0):=by
    have Z:=(tendsto_const_nhds (x:=4*M)).sub aI
    rw [sub_self] at Z
    apply squeeze_zero (fun τ=>sq_nonneg _) (fun τ=>?_) Z
    have S:=parallelogram_law_with_norm ℂ (E τ) W
    have e:‖E τ‖=‖g‖:=(movingRead past τ).norm_map _
    have q:‖W‖=‖g‖:=same_norm P past
    rw [e,q] at S;dsimp only [M];linarith only [S,bound τ]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp sqT

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.coherent_core

import LQG.Phenomenology.SolvableClockWDWCellIsometry

/-! # Complex moving-front amplitudes including their measured phase
Use the genuine isometric cell embedding, not just the probability readout.
It tracks the sign of scalar time and hence the signed gamma components
before squaring, as is necessary for coherent superpositions. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.DensityWeyl Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def waveform (past:Bool)(f:ℝ→ℂ)(x:ℝ):ℂ:=
  if past then waveEnvelope (forwardData f) x else waveEnvelope (backwardData f) (-x)
def movingRead(past:Bool)(τ:ℝ):Spe→ₗᵢ[ℂ]RadiationSpace:=
  (interpolate τ).comp ((physicalBasis concrete_complete).repr.toLinearIsometry.comp (twist (endTime past τ)))

theorem waveform_sq(past:Bool)(f:ℝ→ℂ)(x:ℝ):‖waveform past f x‖^2=outputDensity past f x:=by
  cases past <;> rfl

theorem coherent_front{f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool)(x:ℝ):
    Tendsto (fun τ:ℝ=>fiberWave τ (siteTape (endTime past τ) (P.physical.toLp f)) x) atTop (𝓝 (waveform past f x)):=by
  let n:=fun τ:ℝ=>atCell (x+τ)
  let X:=fun τ:ℝ=>centerTime (n τ)-τ
  have t:Tendsto (fun τ:ℝ=>x+τ) atTop atTop:=tendsto_atTop_add_const_left atTop x tendsto_id
  have nT:Tendsto n atTop atTop:=index_escapes.comp t
  have xT:Tendsto X atTop (𝓝 x):=by
    have q:=tendsto_const_nhds (x:=x) |>.sub (endpoint_error.comp t)
    rw [sub_zero] at q;apply q.congr;intro u;dsimp [X,n];ring
  have U:=actual_rays nT xT P
  have v:Tendsto (fun τ:ℝ=>(siteWeight (n τ):ℂ)*latticePair f (endTime past τ) (n τ)) atTop (𝓝 (waveform past f x)):=by
    cases past
    · apply U.1.congr;intro τ;simp [endTime,X]
    · apply U.2.congr;intro τ;congr 2;dsimp [endTime,X];ring
  have G:Tendsto (fun τ:ℝ=>(sqrt (count (n τ)*clockGap (n τ)):ℂ)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp (gap_normalized.comp nT))
  have E:=v.div G (by norm_num: (1:ℂ)≠0);rw [div_one] at E
  apply E.congr';filter_upwards [t.eventually_ge_atTop (log 4)] with τ hτ
  rw [fiberWave,if_pos hτ]
  change ((siteWeight (n τ):ℂ)*latticePair f (endTime past τ) (n τ))/(sqrt (count (n τ)*clockGap (n τ)):ℂ)=
      ((physicalBasis concrete_complete).repr (twist (endTime past τ) (P.physical.toLp f))) (n τ)/(sqrt (clockGap (n τ)):ℂ)
  rw [coordinate_of_evolved_packet,Real.sqrt_mul (count_pos _).le,show sqrt (count (n τ))=siteWeight (n τ) by rw [←count_weight,Real.sqrt_sq (LQG.Phenomenology.DensityWeyl.weight_pos _).le],Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (LQG.Phenomenology.DensityWeyl.weight_pos _).ne',Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (gap_pos _)).ne']

theorem wave_mem{f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):
    MemLp (waveform past f) 2 volume:=by
  have C:Continuous (waveform past f):=by
    cases past
    · exact (envelope_behaviour (profile_int P).2).1.comp continuous_neg
    · exact (envelope_behaviour (profile_int P).1).1
  apply (memLp_two_iff_integrable_sq_norm C.aestronglyMeasurable).mpr
  by_cases h:‖P.physical.toLp f‖^2=0
  · have D:(∫x,‖waveform past f x‖^2)=0:=by simp_rw [waveform_sq];rw [density_mass P,h]
    have Hf:(P.physical.toLp f)=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have z(x:ℝ):waveform past f x=0:=by
      have v:=coherent_front P past x
      have Z(n:ℕ):(0:LQG.Phenomenology.QuantumDensity.Hilb) n=0:=rfl
      simp only [Hf,siteTape,map_zero,fiberWave,Z,zero_div,ite_self] at v
      exact tendsto_nhds_unique v tendsto_const_nhds
    simp [z]
  · exact Integrable.of_integral_ne_zero (by simp_rw [waveform_sq];rw [density_mass P];exact h)

def limitingWave{f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):RadiationSpace:=(wave_mem P past).toLp _
theorem same_norm{f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):‖limitingWave P past‖=‖P.physical.toLp f‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←hilbert_mass,←density_mass P past];apply integral_congr_ae
  filter_upwards [(wave_mem P past).coeFn_toLp] with x hx;rw [show limitingWave P past x=waveform past f x from hx,waveform_sq]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.coherent_front
#print axioms LQG.Phenomenology.ClockReturn.WDW.same_norm

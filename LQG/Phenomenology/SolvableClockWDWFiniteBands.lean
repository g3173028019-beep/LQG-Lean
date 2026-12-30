import LQG.Phenomenology.SolvableClockWDWDetectorCells

/-! # Finite-resolution moving volume bands have a true limiting Born law
A clock-independent density majorant applies even in the earliest cells.
Bounded log-volume windows can therefore be integrated, rather than
inferring a probability law by integrating a pointwise mode limit. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.SolvableProb LQG.Phenomenology.DensityWeyl Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def packetCeiling(f:ℝ→ℂ):ℝ:=
  (∫k,‖forwardData f k‖ ∂positiveAxis)+(∫k,‖backwardData f k‖ ∂positiveAxis)+packetMoment f/(6*π)

private theorem wave_bound (u:ℝ→ℂ)(t:ℝ):
    ‖waveEnvelope u t‖≤∫k,‖u k‖ ∂positiveAxis:=by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae;exact Eventually.of_forall fun k=>by dsimp only;rw [norm_mul,unit_branch,one_mul]

theorem packetCeiling_nonneg(f:ℝ→ℂ):0≤packetCeiling f:=by
  unfold packetCeiling packetMoment;positivity

theorem uniform_cell {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):‖(siteWeight n:ℂ)*(latticePair f s n)‖≤packetCeiling f:=by
  have q:=scaled_sample F s n
  have z:0≤packetMoment f:=by unfold packetMoment;positivity
  have hN:1≤count n:=by unfold count;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have m:packetMoment f/(6*π)/(count n)^2≤packetMoment f/(6*π):=
    div_le_self (by positivity) (by nlinarith [sq_nonneg (count n-1)])
  have B:=norm_add_le ((siteWeight n:ℂ)*(latticePair f s n-farPair f s n)) ((siteWeight n:ℂ)*farPair f s n)
  rw [show (siteWeight n:ℂ)*(latticePair f s n-farPair f s n)+(siteWeight n:ℂ)*farPair f s n=(siteWeight n:ℂ)*latticePair f s n by ring,traveling_identity F] at B
  have t:=norm_add_le (waveEnvelope (forwardData f) (s+centerTime n)) (waveEnvelope (backwardData f) (s-centerTime n))
  unfold packetCeiling;linarith only [q,m,B,t,wave_bound (forwardData f) (s+centerTime n),wave_bound (backwardData f) (s-centerTime n)]

theorem density_bound {f:ℝ→ℂ}(F:ResolvedInput f)(s u:ℝ):
    0≤resolvedDensity f s u ∧ resolvedDensity f s u≤2*(packetCeiling f)^2:=by
  unfold resolvedDensity;split_ifs with h
  · let n:=atCell u
    have b:=pow_le_pow_left₀ (norm_nonneg _) (uniform_cell F s n) 2
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,count_weight] at b
    have p:=count_pos n
    have e:1≤2*(count n*clockGap n):=by
      have z:=gap_bracket n
      have hn:1≤count n:=by unfold count;linarith [Nat.cast_nonneg (α:=ℝ) n]
      have q:1≤2*(count n*(1/(count n+1))):=by field_simp [show 0<count n+1 by positivity];linarith
      exact q.trans (by gcongr;exact z.1)
    change 0≤‖latticePair f s n‖^2/clockGap n ∧ ‖latticePair f s n‖^2/clockGap n≤_
    constructor
    · positivity [gap_pos n]
    · rw [div_le_iff₀ (gap_pos n)]
      calc _≤2*(count n*clockGap n)*‖latticePair f s n‖^2:=by nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg ‖latticePair f s n‖)]
           _≤_:=by nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤2*clockGap n by positivity [gap_pos n])]
  · constructor <;> positivity

theorem finite_band_distribution {f:ℝ→ℂ}(F:ResolvedInput f)(a b:ℝ):
    Tendsto (fun τ:ℝ=>∫x in a..b,resolvedDensity f τ (x+τ)) atTop
       (𝓝 (∫x in a..b,‖waveEnvelope (backwardData f) (-x)‖^2)) ∧
    Tendsto (fun τ:ℝ=>∫x in a..b,resolvedDensity f (-τ) (x+τ)) atTop
       (𝓝 (∫x in a..b,‖waveEnvelope (forwardData f) x‖^2)):=by
  have aux {s:ℝ→ℝ}{g:ℝ→ℝ}(h:∀x,Tendsto (fun τ:ℝ=>resolvedDensity f (s τ) (x+τ)) atTop (𝓝 (g x))):
      Tendsto (fun τ:ℝ=>∫x in a..b,resolvedDensity f (s τ) (x+τ)) atTop (𝓝 (∫x in a..b,g x)):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>2*(packetCeiling f)^2)
    · exact Eventually.of_forall fun τ=>((readout_meas f (s τ)).comp (measurable_id.add measurable_const)).aestronglyMeasurable
    · apply Eventually.of_forall;intro τ
      exact Eventually.of_forall fun x _=>by
        rw [Real.norm_of_nonneg (density_bound F _ _).1];exact (density_bound F _ _).2
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun x _=>h x
  exact ⟨aux (fun x=>(density_front F x).1),aux (fun x=>(density_front F x).2)⟩

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.finite_band_distribution

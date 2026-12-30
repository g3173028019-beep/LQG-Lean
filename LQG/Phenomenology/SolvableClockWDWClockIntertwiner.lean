import LQG.Phenomenology.SolvableClockWDWWaveOperators

/-! # The true scalar clock translates the coherent radiation profiles
At finite time, translating the log-volume coordinate exactly compensates
the change of cell origin. In the strong limit the two invariant channels
therefore intertwine with opposite spatial translations. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.QuantumDensity MeasureTheory Filter
open scoped Topology
noncomputable section

def translateLog (c:ℝ):RadiationSpace→ₗᵢ[ℂ]RadiationSpace:=
  Lp.compMeasurePreservingₗᵢ ℂ (·+c) (measurePreserving_add_right volume c)
def clockOffset (past:Bool)(c:ℝ):ℝ:=if past then -c else c

theorem shift_cells (v:Hilb)(τ d:ℝ):
    interpolate τ v=translateLog (-d) (interpolate (τ+d) v):=by
  have m:=measurePreserving_add_right (volume:Measure ℝ) (-d)
  have w:(interpolate (τ+d) v:ℝ→ℂ)=ᵐ[volume]fiberWave (τ+d) v:=(fiber_mem _ _).coeFn_toLp
  apply Lp.ext
  filter_upwards [(fiber_mem τ v).coeFn_toLp,Lp.coeFn_compMeasurePreserving (interpolate (τ+d) v) m,m.quasiMeasurePreserving.ae_eq_comp w] with x hx hy hz
  change (fiber_mem τ v).toLp _ x=Lp.compMeasurePreserving _ m _ x
  rw [hx,hy,hz];dsimp only [Function.comp_apply]
  unfold fiberWave;rw [show x+(-d)+(τ+d)=x+τ by ring]

theorem shifted_clock (g:Spe)(past:Bool)(τ c:ℝ):
    movingRead past τ (twist c g)=translateLog (-(clockOffset past c)) (movingRead past (τ+clockOffset past c) g):=by
  change interpolate τ (siteTape (endTime past τ) (twist c g))=
    translateLog _ (interpolate _ (siteTape (endTime past (τ+clockOffset past c)) g))
  have t:endTime past (τ+clockOffset past c)=endTime past τ+c:=by cases past <;> simp [endTime,clockOffset,add_comm]
  have E:siteTape (endTime past τ) (twist c g)=siteTape (endTime past (τ+clockOffset past c)) g:=by
    rw [t];unfold siteTape;rw [twist_add]
  rw [E];exact shift_cells _ _ _

theorem clock_intertwines (g:Spe)(past:Bool)(c:ℝ):
    radiation past (twist c g)=translateLog (-(clockOffset past c)) (radiation past g):=by
  have h:Tendsto (fun τ:ℝ=>τ+clockOffset past c) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
  have q:=((translateLog (-(clockOffset past c))).continuous.continuousAt.tendsto).comp ((strong_radiation past g).comp h)
  apply tendsto_nhds_unique (strong_radiation past (twist c g))
  apply q.congr;intro τ;exact (shifted_clock g past τ c).symm

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.clock_intertwines

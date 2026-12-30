import LQG.Canonical.ADMClockCompactSmearing
import LQG.Canonical.ADMCurvedSmoothStokes
/-! Actual smooth ℝ³ chart and Haar integral realization of the
compact-test ideal and trace. The stock core separately proves
compactness of the *explicit* clock current before using Stokes. -/
namespace LQG.Canonical.CurvedADM.Smooth
open MeasureTheory LQG.Canonical.ADMVariation
noncomputable section
def compactIdeal:TestIdeal chartD where
  good:=Shifts.small
  add:=Shifts.sm_add
  sub:=fun h g=>h.sub g
  mul:=fun h _=>Shifts.sm_mul h
  diff i h:=Shifts.sm_D h (idx i)
def haarTrace (μ:Measure V3) [Measure.IsAddHaarMeasure μ]:StokesTrace chartD compactIdeal ℝ where
  I:=Shifts.integr μ
  add h g:=chart_int_add μ _ _ h g
  exact0 i h:=Shifts.integral_derivative μ h (idx i)

theorem chart_commutes:commuteSpace chartD:=fun i j f=>Shifts.D_comm (idx i) (idx j) f
theorem chart_regular_kg_integral (μ:Measure V3) [Measure.IsAddHaarMeasure μ]
    (m:MetricData Shifts.R)(p:Mat Shifts.R)(ps:∀i j,p i j=p j i)
    (r ri k ki n s:Shifts.R)(hn:Shifts.small n)
    (rr:r*r=clockC m (scalarDensity chartD m p)*clockC m (scalarDensity chartD m p)-
                   clockD m (covMomentum chartD m p))
    (kr:k*k= -clockC m (scalarDensity chartD m p)+r)(ur:ri*r=1)(uk:ki*k=1):
    Shifts.integr μ (clockCanonical chartD m p k (kgC m.half k ri) (kgD m.half ki ri) n s)=0 :=
  integrated_abelian_clock chartD chart_commutes compactIdeal (haarTrace μ) m p ps _ _ _ n s hn
    (kg_symbol_zero _ _ r ri k ki m.half rr kr ur uk m.halves)
end
end LQG.Canonical.CurvedADM.Smooth

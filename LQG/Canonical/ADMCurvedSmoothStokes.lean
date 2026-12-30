import LQG.Canonical.ADMCurvedTangentBracket
import LQG.Canonical.ADMShiftGreen
import Mathlib.Algebra.Ring.GrindInstances
/-! Smooth-function realization on ℝ³ of the general curved ADM jet
bracket. Coordinate derivatives are genuine Fréchet directional derivatives.
The ordinary divergence integrates to zero by the proved compact support
integration by parts, not a supplied zero-flux assumption. -/
namespace LQG.Canonical.CurvedADM.Smooth
open MeasureTheory Vendor.Lightlike LQG.Canonical.ADMVariation
noncomputable section
set_option backward.isDefEq.respectTransparency false
def idx:Ix→Coord | .x=>0 | .y=>1 | .z=>2
def chartD:Derivs Shifts.R where
  d i:=Shifts.D (idx i)
  add i:=Shifts.D_add (idx i)
  sub i:=Shifts.D_sub (idx i)
  mul i a b:=by rw [Shifts.D_mul];ring

theorem small_three (f:Ix→Shifts.R)(hf:∀i,Shifts.small (f i)):
    Shifts.small (three f):=Shifts.sm_add (Shifts.sm_add (hf .x) (hf .y)) (hf .z)
theorem small_beta (n s:Shifts.R)(hn:Shifts.small n)(i:Ix):
    Shifts.small (beta chartD n s i):=by
  change HasCompactSupport (_-_:Shifts.R).1
  exact (Shifts.sm_mul (g:=Shifts.D (idx i) s) hn).sub
    (Shifts.sm_rmul (f:=s) (Shifts.sm_D hn (idx i)))
theorem small_flux (p:Mat Shifts.R)(n s:Shifts.R)(hn:Shifts.small n)(i:Ix):
    Shifts.small (flux p (beta chartD n s) i):=
  small_three _ (fun j=>Shifts.sm_rmul (small_beta n s hn j))

theorem chart_int_add (μ:Measure V3) [Measure.IsAddHaarMeasure μ]
    (a b:Shifts.R)(aa:Shifts.small a)(bb:Shifts.small b):
    Shifts.integr μ (a+b)=Shifts.integr μ a+Shifts.integr μ b := by
  simp only [Shifts.integr,Shifts.ev_add];rw [integral_add (Shifts.ok μ aa) (Shifts.ok μ bb)]

theorem chart_stokes (μ:Measure V3) [Measure.IsAddHaarMeasure μ]
    (v:Vec Shifts.R)(hs:∀i,Shifts.small (v i)):
    Shifts.integr μ (ordinaryDiv chartD v)=0 := by
  have hc(i:Ix):Shifts.small (chartD.d i (v i)):=Shifts.sm_D (hs i) (idx i)
  have z(i:Ix):Shifts.integr μ (chartD.d i (v i))=0:=Shifts.integral_derivative μ (hs i) (idx i)
  unfold ordinaryDiv three
  rw [chart_int_add μ _ _ (Shifts.sm_add (hc .x) (hc .y)) (hc .z),
    chart_int_add μ _ _ (hc .x) (hc .y),z .x,z .y,z .z];ring

/-- The canonically constructed H-H jet, integrated against the true
Lebesgue/Haar measure of the smooth coordinate chart. One compact
lapse suffices for this density identity; to interpret both scalar
Hamiltonians separately on noncompact data one often takes both compact. -/
theorem integrated_chart_HH (μ:Measure V3) [Measure.IsAddHaarMeasure μ]
    (m:MetricData Shifts.R)(p:Mat Shifts.R)(ps:∀i j,p i j=p j i)
    (n s:Shifts.R)(hn:Shifts.small n):
    Shifts.integr μ (canonicalJet chartD m p n s)=
      Shifts.integr μ (shiftDensity chartD m p (shiftVector m.u (beta chartD n s))) := by
  let b:=beta chartD n s
  let v:Vec Shifts.R:=fun i=> -2*flux p b i
  have hb(i:Ix):Shifts.small (b i):=small_beta n s hn i
  have hv(i:Ix):Shifts.small (v i):=Shifts.sm_rmul (small_flux p n s hn i)
  have hs:Shifts.small (shiftDensity chartD m p (shiftVector m.u b)) :=
    small_three _ (fun _=>Shifts.sm_mul (small_three _ (fun i=>Shifts.sm_rmul (hb i))))
  have hd:Shifts.small (ordinaryDiv chartD v):=small_three _ (fun i=>Shifts.sm_D (hv i) (idx i))
  rw [curved_HH_jet chartD m p ps n s,chart_int_add μ _ _ hs hd,chart_stokes μ v hv,add_zero]
end
end LQG.Canonical.CurvedADM.Smooth

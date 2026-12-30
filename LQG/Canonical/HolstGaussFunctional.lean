import LQG.Canonical.MultiplierGauss

/-! Spatially smeared temporal-connection variation of the real Holst
action. Use an action *difference* so integrability of the entire
unperturbed vacuum action is not gratuitously required. The currents'
falloff is explicit; no boundary charge is discarded on an open region. -/
namespace LQG.Canonical.Cartan4
open Matrix MeasureTheory
noncomputable section

def timeActionDiff (μ : Measure V3) (W : Conn) (Z : V→End) (e : Form1) (u : V3→V)
    (t α s : ℝ) :=
  ∫ x,(actionValue α (timeGauge (u x) (fun a=>e a x)) (timeW W Z s) (slice t x)-
     actionValue α (timeGauge (u x) (fun a=>e a x)) W (slice t x)) ∂μ

theorem smeared_time_jet (μ : Measure V3) [Measure.IsAddHaarMeasure μ]
    (W : Conn) (Z : V→End) (e : Form1) (u : V3→V) (t α : ℝ)
    (hw : ∀ x i,DifferentiableAt ℝ (W i) (slice t x)) (hZ : ∀ x,DifferentiableAt ℝ Z (slice t x))
    (hs : ∀ x,MetricConnectionAt W (slice t x)) (hz : ∀ x,isLorentz (Z (slice t x)))
    (he : ∀ x,ChartRegular (triadFlux e) x)
    (hξ : DecayingCurrent μ (gaugeBC (testB Z t) (triadFlux e)))
    (hθ : DecayingCurrent μ (gaugeBC (testR Z t) (triadFlux e)))
    (hint : Integrable
      (eulerTime (intrinsicSlice W t) (extrinsicSlice W t) (triadFlux e) (testB Z t) (testR Z t) α) μ) :
    HasDerivAt (timeActionDiff μ W Z e u t α)
      (∫ x,eulerTime (intrinsicSlice W t) (extrinsicSlice W t) (triadFlux e) (testB Z t) (testR Z t) α x ∂μ) 0 := by
  let Γ:=intrinsicSlice W t
  let K:=extrinsicSlice W t
  let E:=triadFlux e
  let ξ:=testB Z t
  let θ:=testR Z t
  let B:=eulerTime Γ K E ξ θ α
  let D:=fun x=>divCurrent (gaugeBC ξ E) x
  let C:=fun x=>divCurrent (gaugeBC θ E) x
  have rate (x : V3) :
      fiberPair (fiberFlux (fun a=>e a x)) (multiplierForm Γ K ξ θ α x)=B x-D x-α*C x := by
    have xreg : ∀ a,RegularIn ξ x a := fun a=>slice_regular boostCLM (fun _=>Z) t x (fun _=>hZ x) a 0
    have yreg : ∀ a,RegularIn θ x a := fun a=>slice_regular spinCLM (fun _=>Z) t x (fun _=>hZ x) a 0
    exact temporal_parts Γ K E ξ θ α x xreg yreg (he x)
  have di : Integrable D μ:=divCurrent_integrable hξ
  have ci : Integrable C μ:=divCurrent_integrable hθ
  have total : (∫ x,(B x-D x-α*C x) ∂μ)=∫ x,B x ∂μ := by
    have hb : Integrable B μ := hint
    have hbd : Integrable (fun x=>B x-D x) μ := hb.sub di
    rw [integral_sub hbd (ci.const_mul α),integral_sub hb di,integral_const_mul]
    change (∫ x,B x ∂μ)-(∫ x,divCurrent (gaugeBC ξ E) x ∂μ)-α*(∫ x,divCurrent (gaugeBC θ E) x ∂μ)=_
    rw [integral_divCurrent_zero μ _ hξ,integral_divCurrent_zero μ _ hθ]; ring
  have func : timeActionDiff μ W Z e u t α=(fun s=>s*(∫ x,B x ∂μ)) := by
    funext s; unfold timeActionDiff
    have d (x : V3) : actionValue α (timeGauge (u x) (fun a=>e a x)) (timeW W Z s) (slice t x)-
       actionValue α (timeGauge (u x) (fun a=>e a x)) W (slice t x)=s*(B x-D x-α*C x) := by
      rw [multiplier_affine W Z t x (u x) _ s α (hw x) (hZ x) (hs x) (hz x),←rate x]; ring
    simp_rw [d]; rw [integral_const_mul,total]
  rw [func]
  simpa using (hasDerivAt_id (0:ℝ)).mul_const (∫ x,B x ∂μ)

#print axioms smeared_time_jet
end
end LQG.Canonical.Cartan4

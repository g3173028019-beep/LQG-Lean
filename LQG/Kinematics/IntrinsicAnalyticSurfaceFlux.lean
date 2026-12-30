import LQG.Kinematics.IntrinsicCarrierSliceLaw
import LQG.Kinematics.AnalyticSurfaceGaugeLaw
import LQG.Kinematics.AnalyticDiffGaussUnitaries
/-! Exact localized nonabelian flux insertion for arbitrary analytic
level sets on every intrinsic line-generated arc. A finite set of
crossings per compact window, not one globally bounded count, suffices.
Gauge / domain and spatial covariance are separate obligations. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Slices
open PL Set MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
def level (S:Curved.Level) (c:Carrier):Curved.Level where
  F p:=S.F ((chart c).path (p 0))
  analytic:=by
    intro p _
    have ev:AnalyticAt ℝ (fun q:Point=>q 0) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0).toContinuousLinearMap).analyticAt p
    have mid:AnalyticAt ℝ (fun q:Point=>(chart c).path (q 0)) p:=((chart c).analytic_path _ (mem_univ _)).comp ev
    exact (S.analytic _ (mem_univ _)).comp mid
def profile (h:Point→SU2) (c:Carrier) (p:Point):SU2:=h ((chart c).path (p 0))
def simulated (c:Carrier) (A:Connection):Old
  | .inl _=>1
  | .inr (_,s,t)=>A (atPoint c s t)
theorem simulated_meas (c:Carrier):Measurable (simulated c):=by
  apply measurable_pi_iff.mpr;rintro (_|⟨_,s,t⟩)
  · exact measurable_const
  · exact measurable_pi_apply _
def pulse (S:Curved.Level) (h:Point→SU2) (A:Connection) (e:Arc):SU2:=
  Curved.Flux.all (level S e.c) (profile h e.c) (simulated e.c A) (query e)
theorem pulse_meas (S:Curved.Level) (h:Point→SU2):Measurable (pulse S h):=by
  apply measurable_pi_iff.mpr;intro e
  exact ((measurable_pi_apply (query e)).comp (Curved.Flux.all_meas (level S e.c) (profile h e.c))).comp (simulated_meas e.c)
def fullPulse (S:Curved.Level) (h:Point→SU2) (Z:Copies) (c:Carrier):Old:=Curved.Flux.all (level S c) (profile h c) (Z c)
theorem fullPulse_law (S:Curved.Level) (h:Point→SU2):MeasurePreserving (fullPulse S h) copyLaw copyLaw:=
  pi_map (fun _:Carrier=>Curved.law) _ _ (fun c=>Curved.Flux.all_law (level S c) (profile h c))
theorem comparison (S:Curved.Level) (h:Point→SU2):pulse S h ∘ read=read ∘ fullPulse S h:=by
  funext Z e
  let q:Curved.Request:=(template,(chart e.c).clock e.start,(chart e.c).clock e.finish)
  change Curved.Flux.all (level S e.c) (profile h e.c) (simulated e.c (read Z)) (.inr q)=Curved.Flux.all (level S e.c) (profile h e.c) (Z e.c) (.inr q)
  apply Curved.Flux.all_agree;intro s _ t _
  change Z e.c (Curved.arc template ((chart e.c).clock ((chart e.c).path s)) ((chart e.c).clock ((chart e.c).path t)))=Z e.c (Curved.arc template s t)
  rw [Chart.read,Chart.read]
theorem invariant (S:Curved.Level) (h:Point→SU2):MeasurePreserving (pulse S h) law law:=by
  refine ⟨pulse_meas ..,?_⟩
  rw [←read_law.map_eq,Measure.map_map (pulse_meas ..) read_meas,comparison,←Measure.map_map read_meas (fullPulse_law S h).measurable,(fullPulse_law S h).map_eq]
def fluxU (S:Curved.Level) (h:Point→SU2):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (invariant S h)
#print axioms comparison
#print axioms invariant
end LQG.Kinematics.Graph.AnalyticLines.Slices

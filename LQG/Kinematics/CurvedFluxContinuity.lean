import LQG.Kinematics.CurvedFluxUnitary
import LQG.Kinematics.CurvedSpinCharts
import LQG.Kinematics.CurvedFluxParametric
/-! Strong, not uniform-operator-norm, continuity of any pointwise
continuous one-parameter SU(2) profile on a real plane. Compactness of
the configuration-product topology supplies a uniform bound for each
continuous cylinder. We do not confuse that product's Borel sigma
algebra with the cylinder sigma algebra. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open MeasureTheory PL SpinChart
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
variable (h:ℝ→Point→SU2) (hc:∀p,Continuous fun t=>h t p)
include hc
variable (n:Surface.Plane)
def observ (B:Finset Edge) (f:C(Idx B→SU2,ℂ)):C(ℝ,C(PathC,ℂ)):=
  (f.comp ⟨(fun z:ℝ×PathC=>flat B (plane n (h z.1) z.2)),(continuous_pi fun i=>continuous_apply (edge B i)).comp (plane_cont h hc n)⟩).curry
theorem packet_eq (B:Finset Edge) (f:C(Idx B→SU2,ℂ)) (t:ℝ):
    ⇑(U n (h t) (pull B (embed f)))=ᵐ[Curved.law] (observ h hc n B f t):=by
  let m:=(flat_law B).comp (plane_law n (h t))
  change ⇑(Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (embed f)))=ᵐ[Curved.law] _
  rw [←Lp.compMeasurePreserving_comp_apply]
  exact (Lp.coeFn_compMeasurePreserving _ m).trans (m.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar (Idx B)) f))
theorem orbit_cont (B:Finset Edge) (f:C(Idx B→SU2,ℂ)):Continuous (fun t=>U n (h t) (pull B (embed f))):=by
  let v (t:ℝ):=U n (h t) (pull B (embed f))
  let F:=observ h hc n B f
  have bound (s t:ℝ):dist (v s) (v t)≤dist (F s) (F t):=by
    have m:∀ᵐ a ∂Curved.law,‖(v s-v t) a‖≤‖F s-F t‖:=by
      filter_upwards [Lp.coeFn_sub (v s) (v t),packet_eq h hc n B f s,packet_eq h hc n B f t] with a eq es et
      change (v s) a=F s a at es;change (v t) a=F t a at et
      rw [eq];change ‖v s a-v t a‖≤_;rw [es,et]
      exact (F s-F t).norm_coe_le_norm a
    simpa [dist_eq_norm,measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg (F s-F t)) m
  apply continuous_iff_continuousAt.mpr;intro t;apply Metric.continuousAt_iff.mpr;intro ε pos
  obtain ⟨δ,hd,close⟩:=Metric.continuousAt_iff.mp (F.continuousAt (x:=t)) ε pos
  exact ⟨δ,hd,fun s near=>(bound s t).trans_lt (close near)⟩
#print axioms orbit_cont
end LQG.Kinematics.Graph.Curved.Flux

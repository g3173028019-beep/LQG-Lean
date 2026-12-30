import LQG.Kinematics.CurvedFluxContinuity
import LQG.Kinematics.ContinuousSurfaceChart
/-! All mixed analytic-graph Hilbert states, including the new states
orthogonal to the polygonal sector, have strongly continuous one-parameter
Weyl flux evolution. The profile and internal axis may be chosen separately
at each spatial point. This is not continuity of the operator norm. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open MeasureTheory PL SpinChart SpinAxis
set_option backward.isDefEq.respectTransparency false
def regular (n:Surface.Plane) (h:ℝ→Point→SU2):Submodule ℂ Curved.Hilbert where
  carrier:={u|Continuous (fun t=>U n (h t) u)}
  zero_mem':=by change Continuous (fun t=>U n (h t) 0);simpa only [map_zero] using (continuous_const:Continuous (fun _:ℝ=>(0:Curved.Hilbert)))
  add_mem' {u v} hu hv:=by simpa only [Set.mem_ofPred_eq,map_add,Pi.add_def] using hu.add hv
  smul_mem' z v hv:=by simpa only [Set.mem_ofPred_eq,map_smul,Pi.smul_def] using hv.const_smul z
theorem regular_waves (n:Surface.Plane) (h:ℝ→Point→SU2) (hc:∀p,Continuous fun t=>h t p):SpinChart.waves≤regular n h:=by
  apply Submodule.span_le.mpr;rintro _ ⟨⟨B,q⟩,rfl⟩
  change Continuous (fun t=>U n (h t) (pull B (Spin.PW.scale _ q • embed (Spin.PW.graphCoefficient _ q))))
  simpa only [map_smul,Pi.smul_def] using (orbit_cont h hc n B (Spin.PW.graphCoefficient _ q)).const_smul (Spin.PW.scale _ q)
theorem strong_continuity (n:Surface.Plane) (h:ℝ→Point→SU2) (hc:∀p,Continuous fun t=>h t p) (v:Curved.Hilbert):
    Continuous (fun t=>U n (h t) v):=by
  have dense:v∈SpinChart.waves.topologicalClosure:=by rw [SpinChart.total];trivial
  apply continuous_iff_continuousAt.mpr;intro t;apply Metric.continuousAt_iff.mpr;intro ε he
  obtain ⟨w,hw,close⟩:=Metric.mem_closure_iff.mp dense (ε/3) (by positivity)
  have cont:Continuous (fun t=>U n (h t) w):=regular_waves n h hc hw
  obtain ⟨δ,hd,hδ⟩:=Metric.continuousAt_iff.mp (cont.continuousAt (x:=t)) (ε/3) (by positivity)
  refine ⟨δ,hd,?_⟩;intro s hs
  calc dist (U n (h s) v) (U n (h t) v) ≤ dist (U n (h s) v) (U n (h s) w)+dist (U n (h s) w) (U n (h t) w)+dist (U n (h t) w) (U n (h t) v):=dist_triangle4 _ _ _ _
       _<ε:=by rw [(U n (h s)).isometry.dist_eq,(U n (h t)).isometry.dist_eq,dist_comm w v];linarith [hδ hs]
def flow (n:Surface.Plane) (d:Point→Direction) (w:Point→ℝ) (t:ℝ):=U n (fun p=>curve (d p) (w p*t))
theorem flow_cont (n:Surface.Plane) (d:Point→Direction) (w:Point→ℝ) (v:Curved.Hilbert):Continuous (fun t=>flow n d w t v):=
  strong_continuity n _ (fun p=>(Surface.curve_cont _).comp (continuous_const.mul continuous_id)) v
theorem flow_add (n:Surface.Plane) (d:Point→Direction) (w:Point→ℝ) (s t:ℝ) (v:Curved.Hilbert):
    flow n d w (s+t) v=flow n d w s (flow n d w t v):=by
  unfold flow;rw [U_mul];congr 2;funext p;rw [mul_add,add_comm (w p*s),curve_add]
#print axioms strong_continuity
#print axioms flow_cont
#print axioms flow_add
end LQG.Kinematics.Graph.Curved.Flux

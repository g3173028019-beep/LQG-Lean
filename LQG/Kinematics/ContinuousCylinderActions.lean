import LQG.Kinematics.CurvedSpinCharts
import LQG.Kinematics.CurvedFluxParametric
/-! General continuity principle for mixed AL cylinders. A jointly
continuous family of cylinder-measurable measure-preserving point
actions induces a strongly continuous family of Hilbert pullbacks.
The ambient configuration product is usually nonmetrizable; the proof
does not identify its Borel and cylinder sigma algebras. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.CylinderAction
open MeasureTheory SpinChart
open Flux (PathC)
set_option backward.isDefEq.respectTransparency false
variable (A:ℝ→PathC→PathC) (m:∀t,MeasurePreserving (A t) Curved.law Curved.law)
    (c:Continuous (fun z:ℝ×PathC=>A z.1 z.2))
def op (t:ℝ):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (m t)
def observable (B:Finset Edge) (f:C(Idx B→SU2,ℂ)):C(ℝ,C(PathC,ℂ)):=
  (f.comp ⟨(fun z:ℝ×PathC=>flat B (A z.1 z.2)),(continuous_pi fun i=>continuous_apply (edge B i)).comp c⟩).curry
theorem packet (B:Finset Edge) (f:C(Idx B→SU2,ℂ)) (t:ℝ):
    ⇑(op A m t (pull B (embed f)))=ᵐ[Curved.law] (observable A c B f t):=by
  let M:=(flat_law B).comp (m t)
  change ⇑(Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (embed f)))=ᵐ[Curved.law] _
  rw [←Lp.compMeasurePreserving_comp_apply]
  exact (Lp.coeFn_compMeasurePreserving _ M).trans (M.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar (Idx B)) f))
include c in
theorem cylinder (B:Finset Edge) (f:C(Idx B→SU2,ℂ)):Continuous (fun t=>op A m t (pull B (embed f))):=by
  let v (t:ℝ):=op A m t (pull B (embed f))
  let F:=observable A c B f
  have bound (s t:ℝ):dist (v s) (v t)≤dist (F s) (F t):=by
    have p:∀ᵐ a ∂Curved.law,‖(v s-v t) a‖≤‖F s-F t‖:=by
      filter_upwards [Lp.coeFn_sub (v s) (v t),packet A m c B f s,packet A m c B f t] with a eq es et
      change v s a=F s a at es;change v t a=F t a at et
      rw [eq];change ‖v s a-v t a‖≤_;rw [es,et];exact (F s-F t).norm_coe_le_norm a
    simpa [dist_eq_norm,measureUnivNNReal] using Lp.norm_le_of_ae_bound (norm_nonneg (F s-F t)) p
  apply continuous_iff_continuousAt.mpr;intro t;apply Metric.continuousAt_iff.mpr;intro ε pos
  obtain ⟨δ,hd,close⟩:=Metric.continuousAt_iff.mp (F.continuousAt (x:=t)) ε pos
  exact ⟨δ,hd,fun s near=>(bound s t).trans_lt (close near)⟩
def regular:Submodule ℂ Hilbert where
  carrier:={u|Continuous (fun t=>op A m t u)}
  zero_mem':=by change Continuous (fun t=>op A m t 0);simpa only [map_zero] using (continuous_const:Continuous (fun _:ℝ=>(0:Hilbert)))
  add_mem' {u v} hu hv:=by simpa only [Set.mem_ofPred_eq,map_add,Pi.add_def] using hu.add hv
  smul_mem' z v hv:=by simpa only [Set.mem_ofPred_eq,map_smul,Pi.smul_def] using hv.const_smul z
include c in
theorem all_states (v:Hilbert):Continuous (fun t=>op A m t v):=by
  have inc:SpinChart.waves≤regular A m:=by
    apply Submodule.span_le.mpr;rintro _ ⟨⟨B,q⟩,rfl⟩
    change Continuous (fun t=>op A m t (pull B (Spin.PW.scale _ q • embed (Spin.PW.graphCoefficient _ q))))
    simpa only [map_smul,Pi.smul_def] using (cylinder A m c B (Spin.PW.graphCoefficient _ q)).const_smul (Spin.PW.scale _ q)
  have dense:v∈SpinChart.waves.topologicalClosure:=by rw [SpinChart.total];trivial
  apply continuous_iff_continuousAt.mpr;intro t;apply Metric.continuousAt_iff.mpr;intro ε he
  obtain ⟨w,hw,close⟩:=Metric.mem_closure_iff.mp dense (ε/3) (by positivity)
  have cont:Continuous (fun s=>op A m s w):=inc hw
  obtain ⟨δ,hd,hδ⟩:=Metric.continuousAt_iff.mp (cont.continuousAt (x:=t)) (ε/3) (by positivity)
  refine ⟨δ,hd,?_⟩;intro s hs
  calc dist (op A m s v) (op A m t v) ≤ dist (op A m s v) (op A m s w)+dist (op A m s w) (op A m t w)+dist (op A m t w) (op A m t v):=dist_triangle4 _ _ _ _
       _<ε:=by rw [(op A m s).isometry.dist_eq,(op A m t).isometry.dist_eq,dist_comm w v];linarith [hδ hs]
#print axioms all_states
end LQG.Kinematics.Graph.Curved.CylinderAction

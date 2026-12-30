import LQG.Kinematics.ClosedAmbientAnalyticCarrierAtlas
import LQG.Kinematics.ClosedCircleReparametrizedLaw
/-! A joint AL cylinder law on the old intrinsic analytic lines AND all
unparametrized unknotted analytic supports in the ambient orbit of the
actual circle. One measure contains one freely sampled monodromy per
closed carrier, not per partition. Finite meshes use distinct supports;
coincident supports must share frames and winding. Arc coordinates use
one chosen chart per support; chart-lift invariance is by the full
circle sample law, not a separate random sample for the same support. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.CircleCrossings.Mixed
open PL Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open ClosedAtlas
set_option backward.isDefEq.respectTransparency false
abbrev Closed := {s:Set Point // ∃F:Diff,s=carrier F}
def chart (c:Closed):Diff:=c.property.choose
theorem chart_image (c:Closed):c.val=carrier (chart c):=c.property.choose_spec
def site (c:Closed) (t:ℝ):Point:=(chart c).val (embedded t)
theorem on_support (c:Closed) (t:ℝ):site c t∈c.val:=by
  rw [chart_image];exact mem_image_of_mem _ (on_circle t)
theorem separate (c d:Closed) (ne:c≠d):(c.val∩d.val).Finite:=by
  rw [chart_image c,chart_image d]
  exact compact_intersection .. (fun h=>ne (Subtype.ext ((chart_image c).trans (h.trans (chart_image d).symm))))
theorem transverse_not_required (line:Carrier) (c:Closed) {K:Set ℝ} (hk:IsCompact K):
    {s | s∈K ∧ (AnalyticLines.chart line).path s∈c.val}.Finite:=by
  rw [chart_image c];exact moved_circle _ _ hk

abbrev ClosedSamples:=Closed→ClosedCircle.Sample
def closedLaw:Measure ClosedSamples:=infinitePi (fun _:Closed=>ClosedCircle.law)
instance : IsProbabilityMeasure closedLaw:=by unfold closedLaw;infer_instance
abbrev Samples:=Connection × ClosedSamples
def joint:Measure Samples:=AnalyticLines.law.prod closedLaw
instance:IsProbabilityMeasure joint:=by unfold joint;infer_instance
theorem retain_open : MeasurePreserving (Prod.fst:Samples→Connection) joint AnalyticLines.law:=
  measurePreserving_fst

def closedArc (w:Samples) (c:Closed) (s t:ℝ):SU2:=ClosedCircle.transport (w.2 c) s t
theorem cut (w:Samples) (c:Closed) (s r t:ℝ):
    closedArc w c s r*closedArc w c r t=closedArc w c s t:=ClosedCircle.cut ..
theorem wind (w:Samples) (c:Closed) (s:ℝ) (n:ℤ):
    closedArc w c s (s+n)=((w.2 c).1 (ClosedCircle.phase s))⁻¹*(w.2 c).2^n*((w.2 c).1 (ClosedCircle.phase s)):=
    ClosedCircle.winding ..

structure CyclicMesh (J:Type*) where
  choose:J↪Closed
  n:J→ℕ
  cut (j:J):Fin (n j+1)↪o ClosedCircle.Phase
namespace CyclicMesh
variable {J:Type*} (M:CyclicMesh J)
abbrev Cells (j:J):=(Fin (M.n j)→SU2)×SU2
def output (w:ClosedSamples) (j:J):M.Cells j:=
  ClosedCircle.links (M.cut j).toEmbedding (w (M.choose j))
def productLaw:Measure ((j:J)→M.Cells j):=
  infinitePi (fun j=>(graphHaar (Fin (M.n j))).prod H)

theorem reindex (e:J↪Closed):MeasurePreserving (fun w:ClosedSamples=>w ∘ e)
    closedLaw (infinitePi (fun _:J=>ClosedCircle.law)):=by
  have h:=(iIndepFun_infinitePi (P:=fun _:Closed=>ClosedCircle.law)
    (X:=fun _ (x:ClosedCircle.Sample)=>x) (fun _=>measurable_id)).precomp e.injective
  have μ (j:J):HasLaw (fun w:ClosedSamples=>w (e j)) ClosedCircle.law closedLaw:=
    (measurePreserving_eval_infinitePi (fun _:Closed=>ClosedCircle.law) (e j)).hasLaw
  have m:Measurable (fun w:ClosedSamples=>w ∘ e):=measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  exact ⟨m,(h.hasLaw_infinitePi μ m.aemeasurable).map_eq⟩

theorem closed_haar:MeasurePreserving M.output closedLaw M.productLaw:=by
  let p (j:J):=ClosedCircle.links (M.cut j).toEmbedding
  have onCircle (j:J):MeasurePreserving (p j) ClosedCircle.law ((graphHaar (Fin (M.n j))).prod H):=
    ClosedCircle.cyclic_partition _
  have product:MeasurePreserving (fun a:J→ClosedCircle.Sample=>fun j=>p j (a j))
      (infinitePi (fun _:J=>ClosedCircle.law)) M.productLaw:=by
    refine ⟨measurable_pi_iff.mpr (fun j=>(onCircle j).measurable.comp (measurable_pi_apply j)),?_⟩
    rw [infinitePi_map_pi (fun _:J=>ClosedCircle.law) (fun j=>(onCircle j).measurable)]
    simp_rw [(onCircle _).map_eq];rfl
  exact product.comp (reindex M.choose)
theorem actual_joint {I:Type*} (A:Mesh I):
    MeasurePreserving (fun w:Samples=>(A.read w.1,M.output w.2)) joint
      ((Infinite.edgeLaw A.Edges).prod M.productLaw):=
  A.law_on_cells.prod M.closed_haar
end CyclicMesh

/-- Arbitrary changes of the individual chosen winding charts preserve the WHOLE
law, even when their deck signs and basepoint frames differ on every carrier. -/
theorem change_charts (F:Closed→ClosedCircle.Lift):
    MeasurePreserving (fun w:ClosedSamples=>fun c=>(F c).pull (w c)) closedLaw closedLaw:=by
  refine ⟨measurable_pi_iff.mpr (fun c=>(F c).pull_law.measurable.comp (measurable_pi_apply c)),?_⟩
  unfold closedLaw
  rw [infinitePi_map_pi (fun _:Closed=>ClosedCircle.law) (fun c=>(F c).pull_law.measurable)]
  simp_rw [(F _).pull_law.map_eq]
#print axioms retain_open
#print axioms CyclicMesh.actual_joint
#print axioms change_charts
end LQG.Kinematics.Graph.AnalyticLines.CircleCrossings.Mixed

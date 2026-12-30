import LQG.Kinematics.IntrinsicPathRepresentation
/-! Exact ordered-graph reconstruction of arbitrary finite possibly
overlapping, zero-length or reversed intrinsic arc queries. Consequently
independent Haar on all finite meshes plus almost-sure path composition
already characterizes the whole uncountably indexed cylinder law. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Set MeasureTheory MeasureTheory.Measure Finset
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def carriers (B:Finset Arc):Finset Carrier:=B.image Arc.c
def marks (B:Finset Arc) (c:Carrier):Finset ℝ:=insert 0 (B.biUnion (fun e=>if e.c=c then {(chart c).clock e.start,(chart c).clock e.finish} else ∅))
def num (B:Finset Arc) (c:carriers B):ℕ:=(marks B c.val).card-1
theorem count (B:Finset Arc) (c:carriers B):(marks B c.val).card=num B c+1:=by
  have h:(marks B c.val).card>0:=Finset.card_pos.mpr ⟨0,Finset.mem_insert_self ..⟩
  unfold num;omega
def grid (B:Finset Arc):Mesh (carriers B) where
  lines:=Function.Embedding.subtype _
  n:=num B
  time c:=(marks B c.val).orderEmbOfFin (count B c)
def owner (B:Finset Arc) (e:B):carriers B:=⟨e.val.c,mem_image.mpr ⟨e.val,e.property,rfl⟩⟩
theorem both (B:Finset Arc) (e:B):(chart e.val.c).clock e.val.start∈marks B e.val.c ∧ (chart e.val.c).clock e.val.finish∈marks B e.val.c:=by
  constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_biUnion.mpr <;> refine ⟨e.val,e.property,?_⟩ <;> simp
def idx (B:Finset Arc) (e:B) {t:ℝ} (h:t∈marks B e.val.c):Fin (num B (owner B e)+1):=
  ((marks B e.val.c).orderIsoOfFin (count B (owner B e))).symm ⟨t,h⟩
theorem time_idx (B:Finset Arc) (e:B) {t:ℝ} (ht:t∈marks B e.val.c):(grid B).time (owner B e) (idx B e ht)=t:=
  congrArg Subtype.val (((marks B e.val.c).orderIsoOfFin (count B (owner B e))).apply_symm_apply ⟨t,ht⟩)
def reconstruct (B:Finset Arc) (v:(grid B).Edges→SU2) (e:B):SU2:=
  PL.word _ (idx B e (both B e).1) (idx B e (both B e).2) (fun k=>v ⟨owner B e,k⟩)
theorem rec_meas (B:Finset Arc):Measurable (reconstruct B):=
  measurable_pi_iff.mpr (fun e=>((PL.prefix_meas _ (idx B e (both B e).1)).inv.mul (PL.prefix_meas _ (idx B e (both B e).2))).comp
    (measurable_pi_iff.mpr (fun i=>measurable_pi_apply (⟨owner B e,i⟩:(grid B).Edges))))
theorem reconstructs (B:Finset Arc) (w:Bank):reconstruct B ((grid B).read (observe w))=Cylinders.project B (observe w):=by
  funext e;apply ((grid B).word_on_arcs (owner B e) (idx B e (both B e).1) (idx B e (both B e).2) w).trans
  rw [time_idx,time_idx];exact congrArg (observe w) (endpoint_arc e.val)
theorem cell_ext (ν:Measure Connection) [IsProbabilityMeasure ν] (h:ComposeLaw ν)
    (cells:∀B:Finset Arc,MeasurePreserving (grid B).read ν (Infinite.edgeLaw (grid B).Edges)):ν=law:=by
  let P(B:Finset Arc):=law.map (Cylinders.project B)
  apply IsProjectiveLimit.unique (α:=fun _:Arc=>SU2) (P:=P) _ (fun _=>rfl);intro B
  have same (μ:Measure Connection) [IsProbabilityMeasure μ] (has:ComposeLaw μ):
      μ.map (Cylinders.project B)=(μ.map (grid B).read).map (reconstruct B):=by
    have left:=Cylinders.proj_meas B;have right:=(grid B).law_on_cells.measurable
    rw [←represented μ has,Measure.map_map left observe_meas,Measure.map_map right observe_meas,Measure.map_map (rec_meas B) (right.comp observe_meas)]
    exact congrArg (fun f=>Measure.map f (μ.map pin)) (funext fun w=>(reconstructs B w).symm)
  change ν.map (Cylinders.project B)=law.map (Cylinders.project B)
  rw [same ν h,same law true_composition,(cells B).map_eq,(grid B).law_on_cells.map_eq]
#print axioms reconstructs
#print axioms cell_ext
end LQG.Kinematics.Graph.AnalyticLines.Candidate

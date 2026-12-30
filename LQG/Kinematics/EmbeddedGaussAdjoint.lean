import LQG.Kinematics.CofinalEmbeddedNetwork
/-! On the cofinal geometric graph, every globally Gauss-invariant AL
state has a genuinely invariant finite-graph Hilbert adjoint. Endpoint
points that coincide, including crossings of different carrier types,
share *one and the same* local gauge transformation. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh.Grid
open PL Set Filter MeasureTheory
open scoped InnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable (M:Grid)
def nodes:Finset Point:=Finset.univ.image (fun i:M.Atom=>src (M.piece i)) ∪ Finset.univ.image (fun i:M.Atom=>dst (M.piece i))
abbrev Vtx:=Fin (Fintype.card M.nodes)
def site (i:M.Vtx):Point:=((Fintype.equivFin M.nodes).symm i).val
def graph:Graph M.Vtx M.Atom where
  source i:=(Fintype.equivFin M.nodes) ⟨src (M.piece i),Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  target i:=(Fintype.equivFin M.nodes) ⟨dst (M.piece i),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
theorem runs (i:M.Atom):Runs (M.path i) (M.site (M.graph.source i)) (M.site (M.graph.target i)):=by
  simp only [site,graph,Equiv.symm_apply_apply];exact Runs.next _ (.nil _)
def gaugeExtension (h:M.Vtx→SU2) (p:Point):SU2:=if hp:p∈M.nodes then h ((Fintype.equivFin M.nodes) ⟨p,hp⟩) else 1
theorem exact_gauge (h:M.Vtx→SU2):M.gaugeExtension h ∘ M.site=h:=by funext i;simp [site,gaugeExtension,Function.comp_def]
def sample (a:Edge→SU2):M.Atom→SU2:=Network.read M.path (Pin.record a)
theorem sampled:MeasurePreserving M.sample Curved.law (graphHaar M.Atom):=M.measure.comp Pin.record_law
def pull:Space M.Atom→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ M.sampled
theorem pull_continuous (A:C(M.Atom→SU2,ℂ)):M.pull (embed A)=Network.ket M.path A:=by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (embed A) M.sampled).trans
    ((M.sampled.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar M.Atom) A)).trans (Network.raw M.path A).symm)
theorem sample_gauge (g:Point→SU2) (a:Edge→SU2):M.sample (Curved.graph.gauge g a)=M.graph.gauge (g ∘ M.site) (M.sample a):=by
  unfold sample;rw [ArcDiff.gauge_record];funext i;exact (M.runs i).gauge _ _
theorem natural (g:Point→SU2) (v:Space M.Atom):gaugeOp g (M.pull v)=M.pull (M.graph.gaugeL2 (g ∘ M.site) v):=by
  apply Lp.ext
  let a:=gauge_law g;let b:=graph_gauge_haar M.graph (g ∘ M.site)
  have p:=Lp.coeFn_compMeasurePreserving (M.pull v) a
  have q:=a.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v M.sampled)
  have r:=Lp.coeFn_compMeasurePreserving (M.graph.gaugeL2 (g ∘ M.site) v) M.sampled
  have s:=M.sampled.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v b)
  filter_upwards [p,q,r,s] with w hp hq hr hs
  exact hp.trans (hq.trans ((congrArg v (M.sample_gauge g w)).trans (hs.symm.trans hr.symm)))
def adj:=M.pull.toContinuousLinearMap.adjoint
theorem pair (v:Space M.Atom) (y:Hilbert):inner ℂ v (M.adj y)=inner ℂ (M.pull v) y:=M.pull.toContinuousLinearMap.adjoint_inner_right v y
theorem invariant (y:SpinChart.fixed):M.adj y.val∈M.graph.gaussSpace:=by
  intro h;let v:=M.adj y.val;let W:=M.graph.gaugeL2 h;let g:=M.gaugeExtension h
  have eq:gaugeOp g (M.pull v)=M.pull (W v):=by rw [M.natural,M.exact_gauge]
  have same:inner ℂ (W v) v=inner ℂ v v:=by
    calc _=inner ℂ (M.pull (W v)) y.val:=M.pair ..
         _=inner ℂ (gaugeOp g (M.pull v)) (gaugeOp g y.val):=congrArg₂ (inner ℂ) eq.symm (y.property g).symm
         _=inner ℂ (M.pull v) y.val:=(gaugeOp g).inner_map_map _ _
         _=_:=(M.pair ..).symm
  have z:‖W v-v‖^2=0:=by rw [norm_sub_sq (𝕜:=ℂ),same,W.norm_map,inner_self_eq_norm_sq];ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero z))
#print axioms sampled
#print axioms natural
#print axioms invariant
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh.Grid

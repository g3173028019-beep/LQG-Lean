import LQG.Kinematics.CurvedSpinCharts
import LQG.Kinematics.InvariantSpinBasis
/-! The local Gauss group of the mixed refined chart comprises the actual
geometric vertices, including every shared smooth/straight intersection.
No independent copies of the gauge transformation are allowed at the
same spatial point. Finite invariants extend, and chart adjoints of full
invariants are genuine invariant tensors. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.SpinChart
open MeasureTheory PL
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def fixed:Submodule ℂ Curved.Hilbert where
  carrier:={v|∀g,gaugeOp g v=v}
  zero_mem':=by intro g;exact map_zero _
  add_mem':=by intro u v hu hv g;rw [map_add,hu g,hv g]
  smul_mem':=by intro z v hv g;rw [map_smul,hv g]
theorem fixed_closed:IsClosed (fixed:Set Curved.Hilbert):=by
  have eq:(fixed:Set Curved.Hilbert)=⋂g:Point→SU2,{v:Curved.Hilbert|gaugeOp g v=v}:=by ext;simp [fixed]
  rw [eq];exact isClosed_iInter (fun g=>isClosed_eq (gaugeOp g).continuous continuous_id)
def nodes (B:Finset Edge):Finset Point:=Finset.univ.image (fun i:Idx B=>start (edge B i))∪Finset.univ.image (fun i:Idx B=>finish (edge B i))
def graph (B:Finset Edge):Graph (nodes B) (Idx B) where
  source i:=⟨start (edge B i),Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  target i:=⟨finish (edge B i),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
def extend {B:Finset Edge} (h:nodes B→SU2) (p:Point):SU2:=if hp:p∈nodes B then h ⟨_,hp⟩ else 1
theorem at_nodes {B:Finset Edge} (h:nodes B→SU2):(fun p:nodes B=>extend h p.val)=h:=by funext p;simp [extend,p.property]
theorem intertwines (B:Finset Edge) (g:Point→SU2) (u:Space (Idx B)):
    gaugeOp g (pull B u)=pull B ((graph B).gaugeL2 (fun p=>g p.val) u):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply];rfl
def adj (B:Finset Edge):=ContinuousLinearMap.adjoint (pull B).toContinuousLinearMap
theorem adj_inner (B:Finset Edge) (u:Space (Idx B)) (v:Curved.Hilbert):inner ℂ u (adj B v)=inner ℂ (pull B u) v:=
  (pull B).toContinuousLinearMap.adjoint_inner_right u v
theorem to_global (B:Finset Edge) {u:Space (Idx B)} (hu:u∈(graph B).gaussSpace):pull B u∈fixed:=by
  intro g;rw [intertwines];exact congrArg (pull B) (hu _)
theorem to_chart (B:Finset Edge) {v:Curved.Hilbert} (hv:v∈fixed):adj B v∈(graph B).gaussSpace:=by
  intro h;let g:=extend h;let U:=(graph B).gaugeL2 h;let w:=adj B v
  have eq:gaugeOp g (pull B w)=pull B (U w):=by rw [intertwines,at_nodes h]
  have agree:inner ℂ (U w) w=inner ℂ w w:=by
    calc _=inner ℂ (pull B (U w)) v:=adj_inner _ _ _
         _=inner ℂ (gaugeOp g (pull B w)) (gaugeOp g v):=congrArg₂ (inner ℂ) eq.symm (hv g).symm
         _=inner ℂ (pull B w) v:=(gaugeOp g).inner_map_map _ _
         _=_:=(adj_inner _ _ _).symm
  have normEq:‖U w-w‖^2=0:=by rw [norm_sub_sq (𝕜:=ℂ),agree,U.norm_map,inner_self_eq_norm_sq];ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero normEq))
#print axioms intertwines
#print axioms to_chart
end LQG.Kinematics.Graph.Curved.SpinChart

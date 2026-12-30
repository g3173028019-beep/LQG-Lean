import LQG.Kinematics.PinnedCarrierHilbert
import LQG.Kinematics.CurvedGaugeChart
/-! Finite cylinders of actual based transports have precisely the
two-endpoint Gauss constraints induced by their spatial vertices, with
no spurious independent copies of a shared point. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def src (i:Flag):Point:=point i.1 0
def dst (i:Flag):Point:=point i.1 i.2
def nodes (J:Finset Flag):Finset Point:=J.image src ∪ J.image dst
def graph (J:Finset Flag):Graph (nodes J) J where
  source e:=⟨src e.val,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)⟩
  target e:=⟨dst e.val,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩)⟩
def finite (J:Finset Flag) (a:Edge→SU2) (i:J):SU2:=record a i.val
theorem finite_law (J:Finset Flag):MeasurePreserving (finite J) Curved.law (graphHaar J):=
  (Interval.distinct_frames (⟨Subtype.val,Subtype.val_injective⟩:J↪Flag)).comp record_law
def cylinder (J:Finset Flag):Space J→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (finite_law J)
theorem intertwine (J:Finset Flag) (g:Point→SU2) (v:Space J):
    gaugeOp g (cylinder J v)=cylinder J ((graph J).gaugeL2 (fun i=>g i.val) v):=by
  apply Lp.ext
  let o:=finite_law J;let a:=gauge_law g;let b:=graph_gauge_haar (graph J) (fun i=>g i.val)
  have p:=Lp.coeFn_compMeasurePreserving (cylinder J v) a
  have q:=a.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v o)
  have r:=Lp.coeFn_compMeasurePreserving ((graph J).gaugeL2 (fun i=>g i.val) v) o
  have s:=o.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v b)
  filter_upwards [p,q,r,s] with w hp hq hr hs
  refine hp.trans (hq.trans (Eq.trans ?_ (hs.symm.trans hr.symm)));apply congrArg v;funext i
  change g (start (realize i.val.1 0 i.val.2))*w (realize i.val.1 0 i.val.2)*(g (finish (realize i.val.1 0 i.val.2)))⁻¹=_
  rw [(realize_ends ..).1,(realize_ends ..).2];rfl
def extendGauge (J:Finset Flag) (g:nodes J→SU2) (p:Point):SU2:=if h:p∈nodes J then g ⟨p,h⟩ else 1
theorem restrict_extend (J:Finset Flag) (g:nodes J→SU2):(fun i:nodes J=>extendGauge J g i.val)=g:=by funext i;simp [extendGauge,i.property]
theorem fixed_iff (J:Finset Flag) (v:Space J):cylinder J v∈SpinChart.fixed ↔ v∈(graph J).gaussSpace:=by
  constructor
  · intro h g;apply (cylinder J).injective
    have e:=intertwine J (extendGauge J g) v;rw [restrict_extend,h (extendGauge J g)] at e;exact e.symm
  · intro h g;rw [intertwine,h _]
def adj (J:Finset Flag):=(cylinder J).toContinuousLinearMap.adjoint
theorem adj_inner (J:Finset Flag) (v:Space J) (u:Hilbert):inner ℂ v (adj J u)=inner ℂ (cylinder J v) u:=
  (cylinder J).toContinuousLinearMap.adjoint_inner_right v u
theorem adj_fixed (J:Finset Flag) (u:SpinChart.fixed):adj J u.val∈(graph J).gaussSpace:=by
  intro g;let v:=adj J u.val;let W:=(graph J).gaugeL2 g;let h:=extendGauge J g
  have eq:gaugeOp h (cylinder J v)=cylinder J (W v):=by rw [intertwine,restrict_extend]
  have same:inner ℂ (W v) v=inner ℂ v v:=by
    calc _=inner ℂ (cylinder J (W v)) u.val:=adj_inner .. 
         _=inner ℂ (gaugeOp h (cylinder J v)) (gaugeOp h u.val):=congrArg₂ (inner ℂ) eq.symm (u.property h).symm
         _=inner ℂ (cylinder J v) u.val:=(gaugeOp h).inner_map_map _ _
         _=_:=(adj_inner ..).symm
  have z:‖W v-v‖^2=0:=by rw [norm_sub_sq (𝕜:=ℂ),same,W.norm_map,inner_self_eq_norm_sq];ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero z))
#print axioms fixed_iff
#print axioms adj_fixed
end LQG.Kinematics.Graph.Curved.Atlas.Pin


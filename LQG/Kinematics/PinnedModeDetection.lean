import LQG.Kinematics.NonredundantSpinLabels
import LQG.Kinematics.ProductCylinderHilbert
/-! Minimal-support (no spin-zero duplications) magnetic modes separate
all AL vectors on the nonseparable projective-limit Hilbert space. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def restrict (J:Finset Flag) (z:Seed):J→SU2:=fun i=>z i.val
theorem restriction (J:Finset Flag):MeasurePreserving (restrict J) NZLaw (graphHaar J):=Interval.distinct_frames (⟨Subtype.val,Subtype.val_injective⟩:J↪Flag)
def ins (J:Finset Flag):Space J→ₗᵢ[ℂ]Wave:=Lp.compMeasurePreservingₗᵢ ℂ _ (restriction J)
theorem view_chart (J:Finset Flag) (v:Space J):view (cylinder J v)=ins J v:=by
  apply Lp.ext
  have a:=Lp.coeFn_compMeasurePreserving (cylinder J v) conn_law
  have b:=conn_law.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v (finite_law J))
  filter_upwards [a,b,Lp.coeFn_compMeasurePreserving v (restriction J)] with w ha hb hc
  exact ha.trans (hb.trans ((congrArg v (funext (fun i=>congrFun (retrieve w) i.val))).trans hc.symm))
theorem detects (u:Hilbert) (h:∀n p,inner ℂ (bare n p) u=0):u=0:=by
  let T:=innerSL ℂ (view u)
  have each (J:Finset Flag) (v:Space J):ins J v∈T.ker:=by
    let M:=T.ker.comap (ins J).toLinearMap
    have inc:Submodule.span ℂ (Set.range (PW.state J))≤M:=by
      apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩;change inner ℂ (view u) (ins J (PW.state J s))=0
      rw [←view_chart,view.inner_map_map,minimal_chart];exact inner_eq_zero_symm.mp (h _ _)
    have H:=Submodule.topologicalClosure_minimal _ inc (T.isClosed_ker.preimage (ins J).continuous)
    exact H (PW.state_total J (show v∈⊤ from trivial))
  have all:T.ker.topologicalClosure=⊤:=by
    apply LQG.Kinematics.Cyl.total_of_cylinders;intro S hs
    obtain ⟨J,V,m,rfl⟩:=(mem_measurableCylinders S).mp hs
    let f:=indicatorConstLp 2 m (measure_ne_top (graphHaar J) _) (1:ℂ)
    have k:⇑f=ᵐ[graphHaar J] V.indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
    have g:⇑(indicatorConstLp 2 (m.cylinder J) (measure_ne_top NZLaw _) (1:ℂ))=ᵐ[NZLaw] (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
    have eq:indicatorConstLp 2 (m.cylinder J) (measure_ne_top NZLaw _) (1:ℂ)=ins J f:=by
      apply Lp.ext;filter_upwards [g,Lp.coeFn_compMeasurePreserving f (restriction J),(restriction J).quasiMeasurePreserving.ae_eq_comp k] with w hw x y
      refine hw.trans (Eq.trans ?_ (y.symm.trans x.symm))
      change (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)) w=V.indicator (fun _=>(1:ℂ)) (restrict J w)
      by_cases z:restrict J w∈V
      · rw [Set.indicator_of_mem z,Set.indicator_of_mem (show w∈MeasureTheory.cylinder J V from z)]
      · rw [Set.indicator_of_notMem z,Set.indicator_of_notMem (show w∉MeasureTheory.cylinder J V from z)]
    rw [eq];exact each J f
  have top:T.ker=⊤:=T.isClosed_ker.submodule_topologicalClosure_eq.symm.trans all
  have mem:view u∈T.ker:=top ▸ (show view u∈(⊤:Submodule ℂ Wave) from trivial)
  change inner ℂ (view u) (view u)=0 at mem
  exact view.injective ((inner_self_eq_zero.mp mem).trans (map_zero view).symm)
#print axioms view_chart
#print axioms detects
end LQG.Kinematics.Graph.Curved.Atlas.Pin


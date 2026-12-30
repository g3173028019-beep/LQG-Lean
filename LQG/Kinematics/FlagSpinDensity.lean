import LQG.Kinematics.FlagSpinCoordinates
import LQG.Kinematics.ProductCylinderHilbert
/-! The finite-support magnetic states are a complete basis in L² of the
independent physical flag bank, including the uncountably indexed case.
This is not an assertion that bare flags are Gauss-invariant observables. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory
open Spin (Label)
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def extend (J:Finset Inc) (s:J→Label):Mode:=Finsupp.onFinset J (fun i=>if h:i∈J then s ⟨i,h⟩ else 0) (by intro i h;by_contra n;simp [n] at h)
theorem at_chart (J:Finset Inc) (s:J→Label):labels J (extend J s)=s:=by
  funext i;change (if h:i.val∈J then s ⟨i.val,h⟩ else 0)=s i;simp only [dif_pos i.property]
theorem supported (J:Finset Inc) (s:J→Label):(extend J s).support⊆J:=Finsupp.support_onFinset_subset
theorem chart_basis (J:Finset Inc) (s:J→Label):pull J (Spin.PW.state _ s)=basis (extend J s):=by rw [common J _ (supported ..),at_chart]
abbrev magnetic:=Submodule.span ℂ (Set.range basis)
theorem chart_in (J:Finset Inc) (v:Space J):pull J v∈magnetic.topologicalClosure:=by
  let N:=magnetic.topologicalClosure.comap (pull J).toLinearMap
  have inc:Submodule.span ℂ (Set.range (Spin.PW.state J))≤N:=by
    apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩
    change pull J (Spin.PW.state _ s)∈magnetic.topologicalClosure
    rw [chart_basis];exact magnetic.le_topologicalClosure (Submodule.subset_span ⟨_,rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ inc (magnetic.isClosed_topologicalClosure.preimage (pull J).continuous)) (Spin.PW.state_total J (show v∈⊤ from trivial))
theorem total:magnetic.topologicalClosure=⊤:=by
  rw [←magnetic.isClosed_topologicalClosure.submodule_topologicalClosure_eq]
  apply LQG.Kinematics.Cyl.total_of_cylinders
  intro S hs;obtain ⟨J,T,h,rfl⟩:=(mem_measurableCylinders S).mp hs
  let f:=indicatorConstLp 2 h (measure_ne_top (graphHaar J) _) (1:ℂ)
  have repf:⇑f=ᵐ[graphHaar J] T.indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
  have g:⇑(indicatorConstLp 2 (h.cylinder J) (measure_ne_top Fresh.P _) (1:ℂ))=ᵐ[Fresh.P] (cylinder J T).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
  have eq:indicatorConstLp 2 (h.cylinder J) (measure_ne_top Fresh.P _) (1:ℂ)=pull J f:=by
    apply Lp.ext
    filter_upwards [g,Lp.coeFn_compMeasurePreserving f (finite_law J),(finite_law J).quasiMeasurePreserving.ae_eq_comp repf] with w hw x y
    refine hw.trans (Eq.trans ?_ (y.symm.trans x.symm))
    change (cylinder J T).indicator (fun _=>(1:ℂ)) w=T.indicator (fun _=>(1:ℂ)) (restrict J w)
    by_cases z:restrict J w∈T
    · rw [Set.indicator_of_mem z,Set.indicator_of_mem (show w∈cylinder J T from z)]
    · rw [Set.indicator_of_notMem z,Set.indicator_of_notMem (show w∉cylinder J T from z)]
  rw [eq];exact chart_in _ _
def fourier:HilbertBasis Mode ℂ BankH:=HilbertBasis.mk orthonormal (le_of_eq total.symm)
#print axioms chart_basis
#print axioms total
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW


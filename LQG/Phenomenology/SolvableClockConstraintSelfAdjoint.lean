import LQG.Phenomenology.SolvableClockConstraintGraph
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # No free self-adjoint boundary condition at infinite physical volume
Here Θ is the actual zero-offset, parity-even solvable LQC volume constraint,
divided by 12πG. Its unique self-adjoint extension of the finite Jacobi rows
is the operator k² with maximal domain. This is not an assertion about a
Lorentzian full-LQG Hamiltonian or other LQC orderings/sectors. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open Real Complex Set Submodule LinearPMap
open scoped Topology InnerProductSpace
noncomputable section

def physicalConstraint:Spe→ₗ.[ℂ]Spe:=maximalGraph.toLinearPMap

theorem constraint_graph:physicalConstraint.graph=maximalGraph:=by
  apply Submodule.toLinearPMap_graph_eq;rintro ⟨x,y⟩ h hx;change x=0 at hx;subst x
  apply resolvent_injective;simpa using (in_maximal _ _).mp h

theorem constraint_dense:Dense (physicalConstraint.domain:Set Spe):=by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr;apply top_unique
  apply concrete_complete.trans;apply Submodule.topologicalClosure_mono;apply span_le.mpr
  rintro _ ⟨j,rfl⟩;change eigenmode j∈maximalGraph.map (LinearMap.fst ℂ Spe Spe)
  refine ⟨jacobiPair j,?_,rfl⟩;rw [←finite_graph_closure]
  exact finitePairs.le_topologicalClosure (subset_span (mem_range_self _))

private theorem represented(x y:Spe):
    (∀t:Spe,inner ℂ (t-jacobiResolvent t) x=inner ℂ (jacobiResolvent t) y) ↔ jacobiResolvent (x+y)=x:=by
  simp only [inner_sub_left,resolvent_form,_root_.map_add,sub_eq_iff_eq_add]
  constructor
  · intro H;apply ext_inner_left ℂ;intro t;rw [inner_add_right,H,add_comm]
  · intro H t;calc
      inner ℂ t x = inner ℂ t (jacobiResolvent x+jacobiResolvent y) := by rw [H]
      _ = _ := by rw [inner_add_right,add_comm]

theorem maximal_adjoint:maximalGraph.adjoint=maximalGraph:=by
  ext ⟨x,y⟩;rw [Submodule.mem_adjoint_iff,in_maximal,←represented];constructor
  · intro H t;apply sub_eq_zero.mp
    apply H;apply (in_maximal _ _).mpr;rw [add_sub_cancel]
  · intro H a b hab;apply sub_eq_zero.mpr
    have h:jacobiResolvent (a+b)=a:=(in_maximal _ _).mp hab
    simpa only [h,add_sub_cancel_left] using H (a+b)

theorem constraint_selfadjoint:IsSelfAdjoint physicalConstraint:=by
  apply LinearPMap.isSelfAdjoint_def.mpr;apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint constraint_dense,constraint_graph,maximal_adjoint]

theorem no_alternative_extension {A:Spe→ₗ.[ℂ]Spe}(ha:IsSelfAdjoint A)(hf:finitePairs≤A.graph):A=physicalConstraint:=by
  apply LinearPMap.eq_of_eq_graph;rw [constraint_graph]
  have le:maximalGraph≤A.graph:=finite_graph_closure ▸ finitePairs.topologicalClosure_minimal hf ha.isClosed
  have E:A.graph.adjoint=A.graph:=by rw [←LinearPMap.adjoint_graph_eq_graph_adjoint ha.dense_domain,LinearPMap.isSelfAdjoint_def.mp ha]
  apply le_antisymm _ le
  intro p hp;rw [←maximal_adjoint,Submodule.mem_adjoint_iff]
  have h:p∈A.graph.adjoint:=E.symm ▸ hp
  intro a b hab;exact (Submodule.mem_adjoint_iff _ _).mp h a b (le hab)

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.constraint_selfadjoint
#print axioms LQG.Phenomenology.ClockReturn.Spectral.no_alternative_extension

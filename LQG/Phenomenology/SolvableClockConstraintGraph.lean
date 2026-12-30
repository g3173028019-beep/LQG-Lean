import LQG.Phenomenology.SolvableClockJacobiResolvent

/-! # Closure of the actual, initially finite, volume constraint
The (source, response) graph of the finite volume Jacobi operator has exactly
the closure parametrized by q ↦ (Rq,q−Rq). Consequently its maximal domain is
the spectral k⁴-weighted square integrability condition, not all physical L². -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet
open Real Complex Filter Set MeasureTheory Submodule
open scoped Topology InnerProductSpace ENNReal
noncomputable section

def jacobiPair(j:ℕ):Spe×Spe:=(eigenmode j,shiftedColumn j-eigenmode j)
abbrev finitePairs:Submodule ℂ (Spe×Spe):=span ℂ (range jacobiPair)
private abbrev Fst:Spe×Spe→L[ℂ]Spe:=ContinuousLinearMap.fst ℂ Spe Spe
private abbrev Snd:Spe×Spe→L[ℂ]Spe:=ContinuousLinearMap.snd ℂ Spe Spe
private def testPair:Spe×Spe→L[ℂ]Spe:=jacobiResolvent.comp (Fst+Snd)-Fst
abbrev maximalGraph:Submodule ℂ (Spe×Spe):=testPair.ker

theorem in_maximal (x y:Spe):(x,y)∈maximalGraph ↔ jacobiResolvent (x+y)=x:=by
  change jacobiResolvent (x+y)-x=0 ↔ _;exact sub_eq_zero

private def paramGraph:Spe→L[ℂ](Spe×Spe):=jacobiResolvent.prod ((ContinuousLinearMap.id ℂ Spe)-jacobiResolvent)
private theorem param_column(j:ℕ):paramGraph (shiftedColumn j)=jacobiPair j:=by
  change (jacobiResolvent (shiftedColumn j),shiftedColumn j-jacobiResolvent (shiftedColumn j))=_
  rw [resolvent_column];rfl

theorem finite_graph_closure:finitePairs.topologicalClosure=maximalGraph:=by
  apply le_antisymm
  · apply finitePairs.topologicalClosure_minimal _ testPair.isClosed_ker
    apply span_le.mpr;rintro _ ⟨j,rfl⟩
    apply (in_maximal _ _).mpr
    rw [add_sub_cancel, resolvent_column]
  · let M:=finitePairs.topologicalClosure.comap paramGraph.toLinearMap
    have hm:IsClosed (M:Set Spe):=finitePairs.isClosed_topologicalClosure.preimage paramGraph.continuous
    have hi:coreShiftSpan≤M:=by
      apply span_le.mpr;rintro _ ⟨j,rfl⟩
      change paramGraph (shiftedColumn j)∈finitePairs.topologicalClosure;rw [param_column]
      exact finitePairs.le_topologicalClosure (subset_span (mem_range_self _))
    have ht:=coreShiftSpan.topologicalClosure_minimal hi hm;rw [dense_shifted_columns] at ht
    rintro ⟨x,y⟩ h;have hx:jacobiResolvent (x+y)=x:=(in_maximal _ _).mp h
    have p:paramGraph (x+y)∈finitePairs.topologicalClosure:=ht (show x+y∈(⊤:Submodule ℂ Spe) from trivial)
    change (jacobiResolvent (x+y),(x+y)-jacobiResolvent (x+y))∈_ at p
    rwa [hx,add_sub_cancel_left] at p

theorem maximal_graph_ae (x y:Spe):(x,y)∈maximalGraph ↔ (y:ℝ→ℂ)=ᵐ[physicalMeasure]fun k=>(k:ℂ)^2*x k:=by
  rw [in_maximal];constructor
  · intro H;filter_upwards [resolvent_ae (x+y),Lp.coeFn_add x y] with k h1 h2
    have h:=congrArg (fun v:Spe=>v k) H
    change jacobiResolvent (x+y) k=x k at h
    rw [show jacobiResolvent (x+y) k=rValue k*(x+y) k from h1,show (x+y) k=x k+y k from h2] at h
    have nz:1+(k:ℂ)^2≠0:=by exact_mod_cast (by positivity : 1+k^2≠0)
    unfold rValue at h;push_cast at h;field_simp [nz] at h <;> linear_combination h
  · intro H;apply Lp.ext;filter_upwards [resolvent_ae (x+y),Lp.coeFn_add x y,H] with k h1 h2 h3
    change jacobiResolvent (x+y) k=x k
    rw [show jacobiResolvent (x+y) k=rValue k*(x+y) k from h1,show (x+y) k=x k+y k from h2,show y k=(k:ℂ)^2*x k from h3]
    unfold rValue;push_cast;field_simp [show 1+(k:ℂ)^2≠0 by exact_mod_cast (by positivity : 1+k^2≠0)] <;> ring

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.finite_graph_closure
#print axioms LQG.Phenomenology.ClockReturn.Spectral.maximal_graph_ae

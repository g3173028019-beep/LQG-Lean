import LQG.Canonical.SingleLoopCharacterSpace
/-! Equality of the graph closure of the finite spin-network
Hamiltonian with the maximal self-adjoint operator, not just a
symmetric finite matrix or a formally self-adjoint difference rule. -/
namespace LQG.Canonical.SingleLoop.OperatorCore
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace LinearPMap
variable {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private abbrev U:=WithLp.prodContinuousLinearEquiv 2 ℂ K K
private theorem boundary_pair (G:Submodule ℂ (K×K))(z:WithLp 2 (K×K)):
    z∈(G.comap U.toLinearMap)ᗮ ↔ (z.snd,-z.fst)∈G.adjoint:=by
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h a b ab
    have k:=h (WithLp.toLp 2 (a,b)) ab
    rw [WithLp.prod_inner_apply] at k
    change inner ℂ a z.fst + inner ℂ b z.snd=0 at k
    change inner ℂ b z.snd-inner ℂ a (-z.fst)=0
    rw [inner_neg_right];linear_combination k
  · intro h w hw
    have k:=h w.fst w.snd hw
    change inner ℂ w.snd z.snd-inner ℂ w.fst (-z.fst)=0 at k
    rw [inner_neg_right] at k;rw [WithLp.prod_inner_apply]
    change inner ℂ w.fst z.fst+inner ℂ w.snd z.snd=0
    linear_combination k
theorem closures_of_adjoint (A B:Submodule ℂ (K×K))(h:A.adjoint=B.adjoint):
    A.topologicalClosure=B.topologicalClosure:=by
  have ort:(A.comap U.toLinearMap)ᗮ=(B.comap U.toLinearMap)ᗮ:=by
    ext z;rw [boundary_pair,boundary_pair,h]
  have clo:(A.comap U.toLinearMap).topologicalClosure=(B.comap U.toLinearMap).topologicalClosure:=by
    rw [←Submodule.orthogonal_orthogonal_eq_closure,←Submodule.orthogonal_orthogonal_eq_closure,ort]
  let F:WithLp 2 (K×K)≃ₜ K×K:=U.toHomeomorph
  have sets:closure (F ⁻¹' (A:Set (K×K)))=closure (F ⁻¹' (B:Set (K×K))):=by
    ext z
    change z∈(A.comap U.toLinearMap).topologicalClosure ↔ z∈(B.comap U.toLinearMap).topologicalClosure
    rw [clo]
  rw [← F.preimage_closure,← F.preimage_closure] at sets
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe,Submodule.topologicalClosure_coe]
  ext x;have hx:=Set.ext_iff.mp sets (F.symm x)
  simpa only [Set.mem_preimage,F.apply_symm_apply] using hx
theorem graph_closure (b:HilbertBasis ℕ ℂ K):
    (Maximal.finitePart b).graph.topologicalClosure=(Maximal.op b).graph:=by
  have hd:Dense ((Maximal.finitePart b).domain:Set K):=by
    rw [Maximal.finite_domain];exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  have sa:=Maximal.selfAdjoint b
  have h:((Maximal.finitePart b).graph).adjoint=((Maximal.op b).graph).adjoint:=by
    rw [←LinearPMap.adjoint_graph_eq_graph_adjoint hd,←LinearPMap.adjoint_graph_eq_graph_adjoint (Maximal.dense_domain b),
      Maximal.finite_adjoint,LinearPMap.isSelfAdjoint_def.mp sa]
  rw [closures_of_adjoint _ _ h]
  exact le_antisymm ((Maximal.op b).graph.topologicalClosure_minimal le_rfl sa.isClosed) (Maximal.op b).graph.le_topologicalClosure
theorem character_core:
    (Maximal.finitePart CharacterSpace.basis).graph.topologicalClosure=(Maximal.op CharacterSpace.basis).graph:=
  graph_closure _
#print axioms closures_of_adjoint
#print axioms character_core
end
end LQG.Canonical.SingleLoop.OperatorCore

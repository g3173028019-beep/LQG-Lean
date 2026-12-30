import LQG.Canonical.HLLActualGaussianKernel
namespace LQG.Canonical.HLLVectorKernelAlgebra
open ReducedDustSpinCore HLLNativeFiniteWords HLLClosedGraphCutLimit ReducedDustActualPositiveHamiltonian
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 50000
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis I ℂ H)

theorem weak_of_closed_zero (W : Word b) (hs : W.backward=W.forward)
    (ψ : H) (h : (ψ,0)∈(T0 b W).closure.graph) (x : spinCore b) :
    inner ℂ (W.forward x : H) ψ=0 := by
  let A := T0 b W
  have hsym : A.IsFormalAdjoint A := by
    intro u v
    have hu : A u=(W.forward u : H) := (word_reconstruction W u).1
    have hv : A v=(W.forward v : H) := (word_reconstruction W v).1
    rw [hu,hv]
    simpa [hs] using W.pairing u v
  have hd : Dense (A.domain : Set H) := spinCore_dense b
  have hdcl : Dense (A.closure.domain : Set H) := hd.mono A.le_closure.1
  have hle : A ≤ A.closure.adjoint := core_adjoint_le A A hd hd hsym
  have hx : (x.val,(W.forward x : H))∈A.closure.adjoint.graph :=
    LinearPMap.le_graph_of_le hle (T0_graph b W x)
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdcl] at hx
  have he := (Submodule.mem_adjoint_iff _ _).1 hx ψ 0 h
  change inner ℂ 0 x.val-inner ℂ ψ (W.forward x : H)=0 at he
  rw [inner_zero_left,zero_sub,neg_eq_zero] at he
  rw [←inner_conj_symm,he]
  simp

theorem vector_square_sym (D : Fin 3 → Word b) :
    (scale (1/4) (sumW (fun a => comp (adj (D a)) (D a)))).backward =
      (scale (1/4) (sumW (fun a => comp (adj (D a)) (D a)))).forward := by
  simp [scale,sumW,comp,adj]

theorem signed_sym_generic (C : Word b) (D : Fin 3→Word b) (α : ℂ)
    (hα : star α=α) : (hllMMinus α C D).backward=(hllMMinus α C D).forward := by
  simp [hllMMinus,sub,add,scale,sumW,comp,adj,hα]

theorem subtract_generic (C : Word b) (D : Fin 3→Word b) (x : spinCore b) :
    (hllMMinus 0 C D).forward x-(hllMMinus 1 C D).forward x =
      (scale (1/4) (sumW (fun a=>comp (adj (D a)) (D a)))).forward x := by
  simp [hllMMinus,sub,add,scale,comp,adj]

theorem strong_of_weak_esa (W : Word b) (ψ : H)
    (hw : ∀ x : spinCore b,inner ℂ (W.forward x : H) ψ=0)
    (hESA : IsSelfAdjoint (T0 b W).closure) :
    (ψ,0)∈(T0 b W).closure.graph := by
  let A := T0 b W
  have hd : Dense (A.domain : Set H) := spinCore_dense _
  have hdcl : Dense (A.closure.domain : Set H) := hd.mono A.le_closure.1
  have htest : (ψ,0)∈A.closure.adjoint.graph := by
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdcl]
    apply (Submodule.mem_adjoint_iff _ _).2
    intro u z hz
    change inner ℂ z ψ-inner ℂ u 0=0
    rw [inner_zero_right,sub_zero]
    have hclosed : IsClosed {q : H×H | inner ℂ q.2 ψ=0} :=
      isClosed_eq (continuous_snd.inner continuous_const) continuous_const
    have hs : (A.graph : Set (H×H)) ⊆ {q : H×H | inner ℂ q.2 ψ=0} := by
      intro q hq
      obtain ⟨x,hx,hzx⟩ := (LinearPMap.mem_graph_iff A).1 hq
      change inner ℂ q.2 ψ=0
      rw [←hzx]
      have he : A x=(W.forward x : H) := (word_reconstruction W x).1
      rw [he]
      exact hw x
    change (u,z)∈{q : H×H | inner ℂ q.2 ψ=0}
    apply closure_minimal hs hclosed
    have hh : A.IsClosable := T0_closable b W
    change (u,z)∈A.graph.topologicalClosure
    rw [hh.graph_closure_eq_closure_graph]
    exact hz
  rw [LinearPMap.isSelfAdjoint_def.mp hESA] at htest
  exact htest

#print axioms weak_of_closed_zero
#print axioms strong_of_weak_esa

end
end LQG.Canonical.HLLVectorKernelAlgebra

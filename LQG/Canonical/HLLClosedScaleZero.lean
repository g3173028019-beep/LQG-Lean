import LQG.Canonical.HLLClosedVectorColumnZero
namespace LQG.Canonical.HLLClosedScaleZero
open HLLNativeFiniteWords ReducedDustSpinCore HLLClosedGraphCutLimit
open scoped InnerProductSpace LinearPMap Topology
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis I ℂ H)

theorem closed_scale_zero (W : Word b) (c : ℂ) (hc : c≠0) (ψ : H)
    (h : (ψ,0)∈(T0 b (HLLNativeFiniteWords.scale c W)).closure.graph) :
    (ψ,0)∈(T0 b W).closure.graph := by
  let A := T0 b (HLLNativeFiniteWords.scale c W)
  let B := (T0 b W).closure
  let f : H×H→H×H := fun z=>(z.1,c⁻¹ • z.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_const.smul continuous_snd)
  have hclosed : IsClosed (f ⁻¹' (B.graph : Set (H×H))) :=
    (T0_closable b W).closure_isClosed.preimage hf
  have hmap : (A.graph : Set (H×H))⊆f ⁻¹' (B.graph : Set (H×H)) := by
    intro q hq
    obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff A).1 hq
    have hy' : A x=c • (W.forward x:H) := (word_reconstruction (HLLNativeFiniteWords.scale c W) x).1
    have hfq : f q=(x.val,(W.forward x:H)) := by
      apply Prod.ext
      · exact hx.symm
      · change c⁻¹•q.2=_
        rw [←hy,hy',smul_smul,inv_mul_cancel₀ hc,one_smul]
    change f q∈B.graph
    rw [hfq]
    exact LinearPMap.le_graph_of_le (T0 b W).le_closure (T0_graph b W x)
  have hmem : (ψ,0)∈closure (A.graph:Set (H×H)) := by
    change (ψ,0)∈A.graph.topologicalClosure
    have hA : A.IsClosable := T0_closable b _
    rw [hA.graph_closure_eq_closure_graph]
    exact h
  have he := closure_minimal hmap hclosed hmem
  change f (ψ,0)∈B.graph at he
  simpa [f] using he


#print axioms closed_scale_zero
end
end LQG.Canonical.HLLClosedScaleZero

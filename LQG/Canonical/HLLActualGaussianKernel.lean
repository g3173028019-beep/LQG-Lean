import LQG.Canonical.HLLRectangularResolvent
import LQG.Canonical.HLLOriginalPositiveRealization

/-! Domain-sensitive Gaussian scalar zero implication in the existing
canonical-dust-vector-operator-closure.md. Prove it first for the
actual native square using the true closed scalar graph, then apply
it to the original invariant scalar HLL operator (not an ESA
assumption about the nested Lorentzian scalar). -/
namespace LQG.Canonical.HLLActualGaussianKernel
open Set
open scoped InnerProductSpace LinearPMap
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustHilbertOperators LQG.Canonical.ReducedDustGramOperator
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.HLLClosedGraphCutLimit LQG.Canonical.HLLActualPhysicalZeroSector
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis I ℂ H)

theorem square_native_le (W : Word b) :
    T0 b (comp (adj W) W) ≤ gram (T0 b W).closure := by
  let T := T0 b W
  let F := T0 b (adj W)
  have hdT : Dense (T.domain : Set H) := spinCore_dense b
  have hdF : Dense (F.domain : Set H) := spinCore_dense b
  have hp : T.IsFormalAdjoint F := by
    intro x y
    have hx : T x = (W.forward x : H) := (word_reconstruction W x).1
    have hy : F y = (W.backward y : H) := (word_reconstruction (adj W) y).1
    rw [hx,hy]
    exact W.pairing x y
  have hF := core_adjoint_le T F hdT hdF hp
  apply LinearPMap.le_of_le_graph
  intro q hq
  obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff _).1 hq
  let y := W.forward x
  have h1 : (x.val,y.val)∈T.closure.graph :=
    LinearPMap.le_graph_of_le T.le_closure (T0_graph b W x)
  have h2 : (y.val,(W.backward y : H))∈T.closure.adjoint.graph :=
    LinearPMap.le_graph_of_le hF (T0_graph b (adj W) y)
  have hz : T0 b (comp (adj W) W) x = (W.backward y : H) :=
    (word_reconstruction (comp (adj W) W) x).1
  have hh : (W.backward y : H)=q.2 := hz.symm.trans hy
  rw [hx] at h1
  rw [hh] at h2
  rw [gram_actual_graph]
  exact ⟨y.val,h1,h2⟩

theorem native_square_closed_zero (W : Word b) (x : H)
    (hx : (x,0) ∈ (T0 b (comp (adj W) W)).closure.graph) :
    (x,0) ∈ (T0 b W).closure.graph := by
  let T := (T0 b W).closure
  have hc : T.IsClosed := (T0_closable b W).closure_isClosed
  have hd : Dense (T.domain : Set H) := (spinCore_dense b).mono (T0 b W).le_closure.1
  have hGram := gram_selfAdjoint T hd hc
  have hle : (T0 b (comp (adj W) W)).closure ≤ gram T :=
    minimal_le_closed hGram.isClosed (square_native_le b W)
  exact (gram_graph_zero T hd x).1 (LinearPMap.le_graph_of_le hle hx)

#print axioms square_native_le
#print axioms native_square_closed_zero
end
end LQG.Canonical.HLLActualGaussianKernel

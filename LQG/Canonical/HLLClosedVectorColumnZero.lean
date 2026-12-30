import LQG.Canonical.HLLVectorKernelAlgebra
import Mathlib.Topology.Sequences

/-! A genuine closed finite-column vector square has no spurious zero
from the closure. If its closed graph contains (ψ,0), every original
component belongs to its own minimal closed domain and annihilates ψ.
Use the actual native graph approximation and nonnegative norm sums. -/
namespace LQG.Canonical.HLLClosedVectorColumnZero
open HLLNativeFiniteWords ReducedDustSpinCore HLLClosedGraphCutLimit
open Filter Set
open scoped InnerProductSpace LinearPMap Topology
noncomputable section
variable {H I ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]
variable (b : HilbertBasis I ℂ H)

def square (W : ι→Word b) := sumW (fun i=>comp (adj (W i)) (W i))

theorem finite_square_pair (W : ι→Word b) (x : spinCore b) :
    inner ℂ x.val ((square b W).forward x : H)=∑ i,inner ℂ ((W i).forward x : H) ((W i).forward x : H) := by
  simp only [square,sumW,comp,adj,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.coe_sum,inner_sum]
  exact Finset.sum_congr rfl (fun i _=>((W i).pairing x ((W i).forward x)).symm)

theorem individual_square_bound (W : ι→Word b) (x : spinCore b) (i : ι) :
    ‖((W i).forward x : H)‖^2≤‖x.val‖*‖((square b W).forward x:H)‖ := by
  have he := congrArg Complex.re (finite_square_pair b W x)
  have hre (a : H) : (inner ℂ a a).re=‖a‖^2 := @inner_self_eq_norm_sq ℂ H _ _ _ a
  change Complex.reCLM (inner ℂ x.val ((square b W).forward x:H)) =
    Complex.reCLM (∑ i, inner ℂ ((W i).forward x:H) ((W i).forward x:H)) at he
  rw [map_sum] at he
  simp only [Complex.reCLM_apply,hre] at he
  calc
    _≤∑ j,‖((W j).forward x:H)‖^2 := Finset.single_le_sum (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    _=(inner ℂ x.val ((square b W).forward x:H)).re := he.symm
    _≤‖inner ℂ x.val ((square b W).forward x:H)‖ := Complex.re_le_norm _
    _≤_ := norm_inner_le_norm _ _

theorem closed_square_zero (W : ι→Word b) (ψ : H)
    (h : (ψ,0)∈(T0 b (square b W)).closure.graph) (i : ι) :
    (ψ,0)∈(T0 b (W i)).closure.graph := by
  let A := T0 b (square b W)
  have ha : A.IsClosable := T0_closable b _
  have hh : (ψ,0)∈closure (A.graph : Set (H×H)) := by
    change (ψ,0)∈A.graph.topologicalClosure
    rw [ha.graph_closure_eq_closure_graph]
    exact h
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hh
  choose x hx hy using fun n=>(LinearPMap.mem_graph_iff A).1 (hz n)
  have hX : Tendsto (fun n=>(x n : H)) atTop (𝓝 ψ) := by
    have h' := continuous_fst.continuousAt.tendsto.comp ht
    have he : Prod.fst ∘ z = fun n=>(x n:H) := funext (fun n=>(hx n).symm)
    rw [he] at h'
    exact h' 
  have hY : Tendsto (fun n=>((square b W).forward (x n) : H)) atTop (𝓝 0) := by
    have h' := continuous_snd.continuousAt.tendsto.comp ht
    have hEq (n : ℕ) : (z n).2=((square b W).forward (x n):H) :=
      (hy n).symm.trans (word_reconstruction (square b W) (x n)).1
    have he : Prod.snd ∘ z = fun n=>((square b W).forward (x n):H) := funext hEq
    rw [he] at h'
    exact h' 
  have hxN : Tendsto (fun n=>‖(x n : H)‖) atTop (𝓝 ‖ψ‖) := hX.norm
  have hyN : Tendsto (fun n=>‖((square b W).forward (x n):H)‖) atTop (𝓝 0) := by simpa using hY.norm
  have hprod : Tendsto (fun n=>‖(x n:H)‖*‖((square b W).forward (x n):H)‖) atTop (𝓝 0) := by
    simpa using hxN.mul hyN
  have hsq : Tendsto (fun n=>‖((W i).forward (x n):H)‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun n=>sq_nonneg _) (fun n=>individual_square_bound b W (x n) i) hprod
  have hn : Tendsto (fun n=>‖((W i).forward (x n):H)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    have he : Real.sqrt ∘ (fun n=>‖((W i).forward (x n):H)‖^2) =
      fun n=>‖((W i).forward (x n):H)‖ := funext (fun n=>Real.sqrt_sq (norm_nonneg _))
    rw [he] at hsqrt
    simpa only [Real.sqrt_zero] using hsqrt
  have hw : Tendsto (fun n=>((W i).forward (x n):H)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hgraph : ∀ n,((x n:H),((W i).forward (x n):H))∈(T0 b (W i)).closure.graph :=
    fun n=>LinearPMap.le_graph_of_le (T0 b (W i)).le_closure (T0_graph b (W i) (x n))
  exact (T0_closable b (W i)).closure_isClosed.mem_of_tendsto (hX.prodMk_nhds hw)
    (Eventually.of_forall hgraph)

#print axioms finite_square_pair
#print axioms closed_square_zero
end
end LQG.Canonical.HLLClosedVectorColumnZero

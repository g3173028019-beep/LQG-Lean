import LQG.Canonical.HLLVectorKernelAlgebra
namespace LQG.Canonical.HLLVectorKernelDifference
open HLLVectorKernelAlgebra ReducedDustSpinCore HLLNativeFiniteWords HLLClosedGraphCutLimit
open scoped InnerProductSpace LinearPMap
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis I ℂ H)

theorem difference_weak (A B Y : Word b) (ha : A.backward=A.forward) (hb : B.backward=B.forward)
    (hY : ∀ x,A.forward x-B.forward x=Y.forward x) (ψ : H)
    (hA : (ψ,0)∈(T0 b A).closure.graph) (hB : (ψ,0)∈(T0 b B).closure.graph)
    (x : spinCore b) : inner ℂ (Y.forward x : H) ψ=0 := by
  rw [←hY,Submodule.coe_sub,inner_sub_left,
    weak_of_closed_zero b A ha ψ hA,weak_of_closed_zero b B hb ψ hB,sub_zero]

theorem difference_strong (A B Y : Word b) (ha : A.backward=A.forward) (hb : B.backward=B.forward)
    (hY : ∀ x,A.forward x-B.forward x=Y.forward x) (ψ : H)
    (hA : (ψ,0)∈(T0 b A).closure.graph) (hB : (ψ,0)∈(T0 b B).closure.graph)
    (hESA : IsSelfAdjoint (T0 b Y).closure) :
    (ψ,0)∈(T0 b Y).closure.graph :=
  strong_of_weak_esa b Y ψ (difference_weak b A B Y ha hb hY ψ hA hB) hESA

#print axioms difference_weak
#print axioms difference_strong
end
end LQG.Canonical.HLLVectorKernelDifference

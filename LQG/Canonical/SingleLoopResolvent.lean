import LQG.Canonical.FormOperator
import LQG.Canonical.SingleLoopFormEmbedding
/-! Actual unrestricted-spin self-adjoint Hamiltonian and its compact
shifted inverse from the sum of squared graph-preserving vertex rows. -/
namespace LQG.Canonical.SingleLoop.Resolvent
noncomputable section
open FullForm FormGraph
open scoped InnerProductSpace LinearPMap
local instance kInner : InnerProductSpace ℂ K:=(CharacterSpace.sector).innerProductSpace
local instance outInner : InnerProductSpace ℂ out:=WithLp.instProdInnerProductSpace (𝕜:=ℂ) (E:=K) (F:=K)
local instance aInner : InnerProductSpace ℂ ambient:=WithLp.instProdInnerProductSpace (𝕜:=ℂ) (E:=K) (F:=out)
local instance sInner (β:ℝ):InnerProductSpace ℂ (space β):=(space β).innerProductSpace
def data(β:ℝ):FormOperator.Data (space β) K where
  incl:=incl β
  incl_injective:=incl_injective β
  incl_dense:=FormGraph.dense β
  incl_compact:=FormGraph.compact β
abbrev B(β:ℝ):K→L[ℂ]K:=FormOperator.B (data β)
abbrev A(β:ℝ):K→ₗ.[ℂ]K:=FormOperator.A (data β)
theorem selfAdjoint(β:ℝ):IsSelfAdjoint (A β):=FormOperator.selfAdjoint (data β)
theorem compact(β:ℝ):IsCompactOperator (B β):=FormOperator.compact (data β)
theorem weak_eq(β:ℝ)(f:K)(z:space β):
  inner ℂ ((ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=space β) (F:=K) (data β).incl) f) z=inner ℂ f (incl β z):=FormOperator.weak_eq (data β) f z
#print axioms selfAdjoint
#print axioms compact
#print axioms weak_eq
end
end LQG.Canonical.SingleLoop.Resolvent

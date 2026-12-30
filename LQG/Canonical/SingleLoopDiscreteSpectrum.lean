import LQG.Canonical.FormSpectral
import LQG.Canonical.SingleLoopResolvent
/-! Genuine self-adjoint full one-loop form Hamiltonian, with compact
resolvent on nondegenerate SU(2) characters and complete eigenspaces
of finite multiplicity, without a finite-spin cutoff. -/
namespace LQG.Canonical.SingleLoop.Resolvent
noncomputable section
open FullForm FormGraph
open scoped InnerProductSpace LinearPMap
attribute [local instance] kInner outInner aInner sInner
abbrev eig(β:ℝ)(r:ℂ):Submodule ℂ K:=FormOperator.eig (data β) r
theorem shifted_inverse(β:ℝ)(x:(A β).domain):B β (A β x+(x:K))=(x:K):=FormOperator.shifted_inverse (data β) x
theorem finite_multiplicity(β:ℝ)(r:ℂ):FiniteDimensional ℂ (eig β r):=FormOperator.finite_multiplicity (data β) r
theorem complete_eigenmodes(β:ℝ):(⨆r:ℂ,eig β r).topologicalClosure=⊤:=FormOperator.complete_eigenmodes (data β)
#print axioms shifted_inverse
#print axioms finite_multiplicity
#print axioms complete_eigenmodes
end
end LQG.Canonical.SingleLoop.Resolvent

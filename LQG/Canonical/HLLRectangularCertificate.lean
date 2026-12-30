import LQG.Canonical.HLLRectangularResolvent

/-! Package the proved rectangular resolvent equations in the
standard strong-resolvent relation at -1. This carries the exact
finite Gram and exact minimal source operator, not an assumed
convergence result. -/
namespace LQG.Canonical.HLLRectangularCertificate
open Filter
open scoped Topology LinearPMap
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustGramOperator LQG.Canonical.HLLClosedGraphCutLimit
open LQG.Canonical.HLLRectangularResolvent
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*}

def GramResolventLimit (F : ℕ → H →L[ℂ] H) (T : H →ₗ.[ℂ] H) : Prop :=
  ∀ x : H, ∃ u : ℕ → H, ∃ z : H,
    (∀ J, u J+F J (u J)=x) ∧
    (z,x-z) ∈ (gram T).graph ∧ Tendsto u atTop (𝓝 z)

theorem rect_certificate (b : HilbertBasis I ℂ H) (cap : I→ℕ)
    (hc : ∀ j,{i|cap i≤j}.Finite) (W : Word b) :
    GramResolventLimit (finiteGram b cap hc W) (T0 b W).closure := by
  intro x
  exact ⟨fun J => resolventJ b cap hc W J x, resolventLimit b W x,
    fun J => finite_resolvent_equation b cap hc W J x,
    closed_resolvent_equation b W x, rectangular_resolvent_strong b cap hc W x⟩

#print axioms rect_certificate
end
end LQG.Canonical.HLLRectangularCertificate

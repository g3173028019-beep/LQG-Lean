import LQG.Canonical.HLLActualCoreGaugeAction

/-! Original full-word gauge invariance implies restriction to the
actual normalized invariant spin basis, and not merely a compressed
finite-cut operator. -/
namespace LQG.Canonical.HLLActualGaussRestriction
open scoped InnerProductSpace Matrix
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualHaarHolonomyWord
open LQG.Canonical.HLLFiniteCoreStarAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)

theorem fixed_preCore (z : invariantCore Γ) (g : V → SU2) :
    gaugeCore Γ g (J Γ z) = J Γ z := by
  apply Subtype.ext
  change Γ.gaugeL2 g (z.val : Space E) = (z.val : Space E)
  exact z.val.property g

theorem J_P_fixed (x : preCore (E:=E)) (hx : x.val ∈ Γ.gaussSpace) :
    J Γ (P Γ x) = x := by
  apply Subtype.ext
  change (Γ.gaussSpace.orthogonalProjectionOnto x.val : Space E) = x.val
  have h := Γ.gaussSpace.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x.val,hx⟩
  exact congrArg Subtype.val h

/-- A genuine original word invariant under all vertex gauge
transformations restricts exactly on the actual finite Gauss core. -/
theorem gauss_word_exact (W : Word (basis E))
    (hW : ∀ g : V → SU2, gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W)
    (z : invariantCore Γ) :
    J Γ ((actualGaussWord Γ W).forward z) = W.forward (J Γ z) := by
  change J Γ (P Γ (W.forward (J Γ z))) = W.forward (J Γ z)
  apply J_P_fixed
  intro g
  have he := congrArg (fun q : A (E:=E) => q.val (J Γ z)) (hW g)
  rw [gaugeAlg_apply] at he
  have hU : (gaugeCoreEquiv Γ g).symm (J Γ z) = J Γ z := by
    apply (gaugeCoreEquiv Γ g).injective
    rw [(gaugeCoreEquiv Γ g).apply_symm_apply]
    exact (fixed_preCore Γ z g).symm
  rw [hU] at he
  exact congrArg Subtype.val he

theorem gauss_word_exact_adjoint (W : Word (basis E))
    (hW : ∀ g : V → SU2, gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W)
    (z : invariantCore Γ) :
    J Γ ((actualGaussWord Γ W).backward z) = W.backward (J Γ z) := by
  have he (g : V → SU2) : gaugeAlg Γ g (ofWord (basis E) (adj W)) =
      ofWord (basis E) (adj W) := by
    rw [ofWord_star,gaugeAlg_star,hW]
  exact gauss_word_exact Γ (adj W) he z

#print axioms gauss_word_exact
#print axioms gauss_word_exact_adjoint
end
end LQG.Canonical.HLLActualGaussRestriction

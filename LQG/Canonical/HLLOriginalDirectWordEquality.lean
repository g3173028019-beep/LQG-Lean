import LQG.Canonical.HLLRectangularResolvent
import LQG.Canonical.HLLOriginalPositiveRealization

/-! Apply the proved rectangular-graph strong resolvent convergence
to the actual original complete signed HLL Gauss operator.
The abstract word used in the intermediate Hilbert proof is now
exactly the genuine model derived in HLLOriginalPositiveRealization. -/
namespace LQG.Canonical.HLLOriginalDirectWordEquality
open Filter
open scoped Topology LinearPMap
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.Block LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustGramOperator
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Canonical.HLLActualSpinCutProjection
open LQG.Canonical.HLLClosedGraphCutLimit LQG.Canonical.HLLRectangularResolvent
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 25000
attribute [local irreducible] gaussBasis gaussSigned signed actualVolume
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)

theorem directWord_eq_T0 {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis I ℂ H) (W : Word b) :
    (LinearPMap.mk (spinCore b) ((spinCore b).subtype.comp W.forward)) = T0 b W := by
  refine LinearPMap.ext (f:=LinearPMap.mk (spinCore b) ((spinCore b).subtype.comp W.forward))
    (g:=T0 b W) rfl ?_
  intro x h₁ h₂
  exact (word_reconstruction W ⟨x,h₁⟩).1.symm

theorem native_source_eq (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    sourceSigned Γ C T p v = T0 (gaussBasis Γ) (gaussSigned Γ C T p v) := by
  unfold sourceSigned
  exact directWord_eq_T0 (gaussBasis Γ) (gaussSigned Γ C T p v)


#print axioms native_source_eq
end
end LQG.Canonical.HLLOriginalDirectWordEquality

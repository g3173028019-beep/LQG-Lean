import LQG.Canonical.HLLOriginalScalarWord
import LQG.Canonical.HLLGaussSquareClosure
import LQG.Canonical.HLLOriginalDirectWordEquality

/-! Actual original Gaussian signed zero-domain implication, applying
the checked true Gauss scalar square compression and unbounded closed
scalar Gram proof to the literal original source. -/
namespace LQG.Canonical.HLLOriginalScalarKernel
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Canonical.HLLOriginalScalarGauge LQG.Canonical.HLLOriginalScalarWord
open LQG.Canonical.HLLGaussSquareClosure LQG.Canonical.HLLOriginalDirectWordEquality
open LQG.Canonical.HLLClosedGraphCutLimit
open scoped LinearPMap
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
attribute [local irreducible] gaussBasis gaussSigned signed scalarRaw vectorRaw
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)

/-- On the actual Gauss-reduced Hilbert space, a minimal original
Gaussian signed zero vector is in the true closed scalar domain and
the scalar vanishes. This uses no ESA assumption for the full scalar. -/
def gaussian_scalar_closed_zero (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (hp : p.brown=false) (x : Γ.gaussSpace)
    (hx : (x,0) ∈ (T0 (gaussBasis Γ)
      (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (signed Γ C T p v))).closure.graph) :=
  gauss_closed_scalar_zero (basis E) (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ)
    (signed Γ C T p v) (scalarRaw Γ C T p v) (vectorRaw Γ C T p v)
    (raw_gaussian_eq Γ C T p v hp)
    (fun z => gauss_word_exact Γ (scalarRaw Γ C T p v) (scalar_invariant Γ C T p v) z) x
    hx

#print axioms gaussian_scalar_closed_zero
end
end LQG.Canonical.HLLOriginalScalarKernel

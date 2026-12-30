import LQG.Canonical.HLLActualJointVectorSubtract
import LQG.Canonical.HLLVectorKernelDifference
import LQG.Canonical.HLLVectorKernelAlgebra

/-! Original Gaussian/Brown signed primitives imply the true weak
vector-square zero on every actual normalized Gauss test, by operator
subtraction, not a finite expectation or classical equation. The
upgrade to the strong domain is separated into the ESA theorem. -/
namespace LQG.Canonical.HLLActualJointVectorWeak
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore HLLActualGaussRestriction
open HLLActualVertexVolumeGauge HLLActualVolumeScale HLLActualCloverCovariance
open HLLOriginalPositiveRealization HLLOriginalScalarGauge HLLOriginalScalarWord
open HLLClosedGraphCutLimit HLLActualGaussRestriction HLLActualEuclideanVectorGauge
open HLLFiniteCoreStarAlgebra HLLActualCoreGaugeAction HLLActualJointVectorSquare HLLActualJointVectorSubtract
open ReducedDustActualPositiveHamiltonian HLLVectorKernelAlgebra HLLVectorKernelDifference
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 50000

variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)
attribute [local irreducible] gaussBasis signed scalarRaw vectorRaw

/-- Inferred proof-term wrappers prevent unnecessary unfolding of
the original nested scalar word when checking its exact subtraction. -/
def joint_weak (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (ψ : Γ.gaussSpace)
    (hG : (ψ,0)∈(T0 (gaussBasis Γ) (gaussSigned Γ C T (gaussian p) v)).closure.graph)
    (hB : (ψ,0)∈(T0 (gaussBasis Γ) (gaussSigned Γ C T (brown p) v)).closure.graph)
    (x : invariantCore Γ) :=
  difference_weak (gaussBasis Γ)
    (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (signed Γ C T (gaussian p) v))
    (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (signed Γ C T (brown p) v))
    (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (vectorSquare Γ C T p v))
    (gaussSigned_sym Γ C T (gaussian p) v) (gaussSigned_sym Γ C T (brown p) v)
    (gauss_subtract Γ C T p v) ψ hG hB x

def joint_strong_square (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (ψ : Γ.gaussSpace)
    (hG : (ψ,0)∈(T0 (gaussBasis Γ) (gaussSigned Γ C T (gaussian p) v)).closure.graph)
    (hB : (ψ,0)∈(T0 (gaussBasis Γ) (gaussSigned Γ C T (brown p) v)).closure.graph)
    (hESA : IsSelfAdjoint (T0 (gaussBasis Γ) (vecGauss Γ C T p v)).closure) :=
  difference_strong (gaussBasis Γ)
    (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (signed Γ C T (gaussian p) v))
    (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (signed Γ C T (brown p) v))
    (gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) (vectorSquare Γ C T p v))
    (gaussSigned_sym Γ C T (gaussian p) v) (gaussSigned_sym Γ C T (brown p) v)
    (gauss_subtract Γ C T p v) ψ hG hB hESA

#print axioms joint_weak
#print axioms joint_strong_square
end
end LQG.Canonical.HLLActualJointVectorWeak

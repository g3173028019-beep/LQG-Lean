import LQG.Canonical.HLLOriginalScalarKernel
import LQG.Canonical.HLLVectorKernelAlgebra

/-! Original Gaussian/Brown signed primitives imply the true weak
vector-square zero on every actual normalized Gauss test, by operator
subtraction, not a finite expectation or classical equation. The
upgrade to the strong domain is separated into the ESA theorem. -/
namespace LQG.Canonical.HLLActualJointVectorSquare
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore HLLActualGaussRestriction
open HLLActualLorentzGauge HLLActualVertexVolumeGauge HLLActualVolumeScale HLLActualCloverCovariance
open HLLOriginalPositiveRealization HLLOriginalScalarGauge HLLOriginalScalarWord
open HLLClosedGraphCutLimit HLLActualGaussRestriction HLLActualEuclideanVectorGauge
open HLLFiniteCoreStarAlgebra HLLActualCoreGaugeAction
open ReducedDustActualPositiveHamiltonian HLLVectorKernelAlgebra
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 50000

variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)
attribute [local irreducible] gaussBasis signed scalarRaw vectorRaw

def vectorSquare (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) : Word (basis E) :=
  scale (1/4) (sumW (fun a : Fin 3 => comp (adj (vectorRaw Γ C T p v a)) (vectorRaw Γ C T p v a)))

theorem vectorSquare_symmetric (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    (vectorSquare Γ C T p v).backward=(vectorSquare Γ C T p v).forward := by
  exact vector_square_sym (basis E) _

def vectorSquare_invariant (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (g : V→SU2) :=
  fixed_scale Γ g (1/4) _
    (vector_square_invariance Γ g C v (vertexVolWord Γ T (alScale p.beta p.lp2) v)
      (vertexVol_invariant Γ T (alScale p.beta p.lp2) v g) p.beta p.kappa p.lp2)

def vecGauss (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :=
  actualGaussWord Γ (vectorSquare Γ C T p v)

theorem vecGauss_symmetric (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    (vecGauss Γ C T p v).backward=(vecGauss Γ C T p v).forward := by
  change (P Γ).comp ((vectorSquare Γ C T p v).backward.comp (J Γ)) =
    (P Γ).comp ((vectorSquare Γ C T p v).forward.comp (J Γ))
  rw [vectorSquare_symmetric]


#print axioms vectorSquare_invariant
#print axioms vecGauss_symmetric
end
end LQG.Canonical.HLLActualJointVectorSquare

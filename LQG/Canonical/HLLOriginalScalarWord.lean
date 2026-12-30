import LQG.Canonical.HLLOriginalScalarGauge
import LQG.Canonical.HLLSquareCompression
import LQG.Canonical.HLLOriginalPositiveRealization

/-! Original Gaussian scalar domain consequence for the prior
canonical-dust-vector-operator-closure proof. The true scalar word
is defined by the same original holonomies, volume, global K and
Lorentzian nested words as the complete signed Hamiltonian. -/
namespace LQG.Canonical.HLLOriginalScalarWord
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualVolumeScale
open LQG.Canonical.HLLActualCloverCovariance LQG.Canonical.HLLActualSignedPrimitiveGauge
open LQG.Canonical.HLLActualLorentzGauge LQG.Canonical.HLLActualEuclideanVectorGauge
open LQG.Canonical.HLLOriginalPositiveRealization LQG.Canonical.HLLActualCoreGaugeAction
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLClosedGraphCutLimit
open LQG.Canonical.HLLActualGaussianKernel
open scoped LinearPMap InnerProductSpace
open LQG.Canonical.HLLOriginalScalarGauge LQG.Canonical.HLLSquareCompression
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
attribute [local irreducible] gaussBasis
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)

def gauss_alpha_zero_square (A : Word (basis E)) (D : Fin 3 → Word (basis E))
    (ha : ∀ g, fixedWord Γ g A) (x : invariantCore Γ) :=
  compress_gaussian_square (basis E) (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) A D
    (fun z => gauss_word_exact Γ A ha z) x

theorem raw_gaussian_eq (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (hp : p.brown=false) :
    signed Γ C T p v = hllMMinus 0 (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) := by
  change hllMMinus p.alpha (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) = _
  rw [show p.alpha=0 by simp [Params.alpha,hp]]

/-- The two checked actual model identities making up the original
Gaussian square: exact source alpha=0 formula and exact full Gauss
restriction of the scalar adjoint-square. Keep the proof components
separate to avoid repeated elaboration of the entire physical word. -/
def gaussian_square_components (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (hp : p.brown=false) (x : invariantCore Γ) :=
  And.intro (raw_gaussian_eq Γ C T p v hp)
    (gauss_alpha_zero_square Γ (scalarRaw Γ C T p v) (vectorRaw Γ C T p v)
      (scalar_invariant Γ C T p v) x)

#print axioms gaussian_square_components
end
end LQG.Canonical.HLLOriginalScalarWord

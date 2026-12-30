import LQG.Canonical.HLLOrderedUnitaryLimit
import LQG.Canonical.HLLOriginalDirectWordEquality
import LQG.Canonical.HLLOriginalPositiveRealization

/-! The previously reported original positive HLL finite-spin
approximation result, instantiated on the actual normalized Gauss
Hilbert space, true signed volume/holonomy words, and the two
physical Gaussian/Brown choices. All spectral interfaces are
universal standard Hilbert operator theorems, explicitly separated
from the model proofs. The proof-term declarations retain their exact
inferred proposition; the actual T0/sourceSigned graph equality is
proved in HLLOriginalDirectWordEquality. -/
namespace LQG.Canonical.HLLOriginalOrderedDynamics
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualVertexVolumeGauge
open LQG.Canonical.HLLActualCloverCovariance LQG.Canonical.HLLActualSpinCutProjection
open LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.HLLNativeOuterResolvent LQG.Canonical.HLLOrderedUnitaryLimit
open LQG.Canonical.HLLOrderedFormLimit
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
attribute [local irreducible] gaussBasis gaussSigned signed actualVolume
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : LQG.Kinematics.Graph V E)

/-- Actual outer monotone form resolvent convergence of the specified
native signed local operator. -/
def original_outer_resolvent (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (roots : SpectralOcticRoot Γ.gaussSpace)
    (S : SpectralFormContinuation Γ.gaussSpace) (mono : MonotoneStackFormTheorem Γ.gaussSpace V) :=
  native_outer_resolvent roots S mono (invariantCore Γ) (sourceSigned Γ C T p)
    (sourceAdjoint Γ C T p) (actual_native_core Γ C T p)

/-- The original note's two ordered compact-time strong unitary limits
on the actual finite HLL Gauss Hilbert states, first J→∞ at fixed
bounded regulator and then removing the regulator. -/
def original_ordered_unitary (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (roots : SpectralOcticRoot Γ.gaussSpace) (stone : StoneTheorem Γ.gaussSpace)
    (S : SpectralRegulatorTheory Γ.gaussSpace)
    (mono : MonotoneStackFormTheorem Γ.gaussSpace V) (U : UnitaryContinuity Γ.gaussSpace) :=
  native_ordered_unitary roots stone S mono U (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ)
    (gaussSigned Γ C T p)

#print axioms original_outer_resolvent
#print axioms original_ordered_unitary
end
end LQG.Canonical.HLLOriginalOrderedDynamics

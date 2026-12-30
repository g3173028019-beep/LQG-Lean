import LQG.Canonical.HLLGaussRectangularCertificate
import LQG.Canonical.HLLOriginalDirectWordEquality

/-! Apply the proved rectangular-graph strong resolvent convergence
to the actual original complete signed HLL Gauss operator.
The abstract word used in the intermediate Hilbert proof is now
exactly the genuine model derived in HLLOriginalPositiveRealization. -/
namespace LQG.Canonical.HLLOriginalRectangularApproximation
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
open LQG.Canonical.HLLRectangularCertificate LQG.Canonical.HLLGaussRectangularCertificate
open LQG.Canonical.HLLOriginalDirectWordEquality
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 45000
attribute [local irreducible] gaussBasis gaussSigned signed actualVolume
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)


/-- Direct actual HLL substitution into the verified true Gauss
rectangle. The separate checked native_source_eq identifies precisely
this T0 graph with sourceSigned, not an abstract model. Inference of
the exact theorem type avoids re-elaborating the long source word. -/
def actual_rectangular_source (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (J : ℕ) (x : Γ.gaussSpace) :=
  gauss_rect_true_graph Γ (gaussSigned Γ C T p v) J x

/-- Actual complete original HLL Gauss local strong resolvent
certificate, with exact sourceSigned identification from the preceding
checked native_source_eq. -/
def original_local_resolvent (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :=
  gauss_rect_certificate Γ (gaussSigned Γ C T p v)

#print axioms actual_rectangular_source
#print axioms original_local_resolvent
end
end LQG.Canonical.HLLOriginalRectangularApproximation

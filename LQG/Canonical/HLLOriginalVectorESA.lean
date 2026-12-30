import LQG.Canonical.HLLActualRootedVolumeGrowth
import LQG.Canonical.HLLActualReorientationBand
import LQG.Canonical.HLLActualVectorSquareMain
import LQG.Canonical.HLLActualGaussReductionESA

/-! COMPLETE original fixed-graph vector-square ESA on the genuine
normalized full and Gauss Haar Hilbert spaces, translating the prior
canonical-dust-vector-operator-closure proof. All local HLL physical
model data, source/target flux and h, AL volume, rectangular all-spin
bounds, finite column growth, actual reorientation and Gauss
restriction are concrete. The two remaining inputs are universal
standard spectral and analytic-vector operator theorems, not HLL
operator conclusions. -/
namespace LQG.Canonical.HLLOriginalVectorESA
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.Graph.Spin.Block
open HLLActualGaussSpinCore HLLActualGaussRestriction HLLActualHolonomyBandGrowth
open HLLOriginalPositiveRealization HLLActualJointVectorSquare HLLActualCloverCovariance HLLActualVertexVolumeGauge
open HLLActualVolumeScale HLLActualHaarHolonomyWord HLLActualALVolumeWord
open HLLNativeFiniteWords HLLClosedGraphCutLimit HLLActualCoreGaugeAction HLLFiniteCoreStarAlgebra
open HLLActualRootedVolumeGrowth HLLActualCutHolonomyDelta HLLActualReorientationBand
open HLLActualVectorSquareMain HLLVectorColumnNelson HLLVectorWordGrowth HLLActualGaussReductionESA
open scoped InnerProductSpace LinearPMap
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
variable {E V : Type} [Fintype E] [Fintype V] [LinearOrder E] (Γ : Graph V E)

theorem actual_original_vector_esa (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (c : ℝ) (hκ : 0≤alScale p.beta p.lp2) (hc : 0≤c)
    (spectral : FiniteRootIntegral (alScale p.beta p.lp2) c)
    (nelson : NelsonColumnSquare (basis E) (Fin 3)) :
    IsSelfAdjoint (T0 (basis E) (vectorSquare Γ C T p v)).closure := by
  apply original_full_vector_square_esa Γ nelson C T p v
  intro e i j
  exact vertex_comm_growth Γ (alScale p.beta p.lp2) T v
    (fun e i j=>rootedComm_growth (alScale p.beta p.lp2) c hκ hc spectral (T.tangent v) e i j) e i j

/-- Essential self-adjointness of the actual Gauss restricted vector
square, not merely the finite truncated matrix. -/
theorem actual_original_vector_gauss_esa (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (c : ℝ) (hκ : 0≤alScale p.beta p.lp2) (hc : 0≤c)
    (spectral : FiniteRootIntegral (alScale p.beta p.lp2) c)
    (nelson : NelsonColumnSquare (basis E) (Fin 3)) :
    IsSelfAdjoint (T0 (gaussBasis Γ) (vecGauss Γ C T p v)).closure := by
  change IsSelfAdjoint (T0 (gaussBasis Γ) (actualGaussWord Γ (vectorSquare Γ C T p v))).closure
  exact actualGaussReductionESA Γ _ (vectorSquare_symmetric Γ C T p v)
    (fun g=>vectorSquare_invariant Γ C T p v g)
    (actual_original_vector_esa Γ C T p v c hκ hc spectral nelson)

#print axioms actual_original_vector_esa
#print axioms actual_original_vector_gauss_esa
end
end LQG.Canonical.HLLOriginalVectorESA

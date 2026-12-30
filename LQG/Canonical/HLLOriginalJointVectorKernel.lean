import LQG.Canonical.HLLOriginalVectorESA
import LQG.Canonical.HLLClosedScaleZero
import LQG.Canonical.HLLActualJointVectorWeak
import LQG.Canonical.HLLClosedVectorColumnZero
import LQG.Canonical.HLLOriginalScalarKernel

/-! Original Gaussian + Brown positive-clock joint zero implies the
actual closed scalar and every actual closed vector component zero,
on the fixed finite original graph. Uses the now-proved genuine
vector-square ESA, not a weak annihilation condition. -/
namespace LQG.Canonical.HLLOriginalJointVectorKernel
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.Graph.Spin.Block
open HLLNativeFiniteWords ReducedDustSpinCore HLLClosedGraphCutLimit HLLActualGaussSpinCore
open HLLOriginalPositiveRealization HLLOriginalScalarGauge HLLOriginalScalarKernel
open HLLActualJointVectorSquare HLLActualJointVectorSubtract HLLActualJointVectorWeak
open HLLClosedVectorColumnZero HLLClosedScaleZero HLLActualVectorSquareMain HLLOriginalDirectWordEquality
open HLLActualCloverCovariance HLLActualVertexVolumeGauge HLLActualVolumeScale
open HLLOriginalVectorESA HLLActualGaussReductionESA HLLActualCutHolonomyDelta
open HLLVectorColumnNelson
open scoped InnerProductSpace LinearPMap Topology
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] [LinearOrder E] (Γ : Graph V E)
attribute [local irreducible] gaussBasis

theorem original_joint_closed_components (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (c : ℝ) (hκ : 0≤alScale p.beta p.lp2) (hc : 0≤c)
    (spectral : FiniteRootIntegral (alScale p.beta p.lp2) c)
    (nelson : NelsonColumnSquare (basis E) (Fin 3)) (ψ : Γ.gaussSpace)
    (hG : (ψ,0)∈(sourceSigned Γ C T (gaussian p) v).closure.graph)
    (hB : (ψ,0)∈(sourceSigned Γ C T (brown p) v).closure.graph) :
    (ψ,0)∈(T0 (gaussBasis Γ) (scalarGauss Γ C T (gaussian p) v)).closure.graph ∧
      ∀ a : Fin 3, ((ψ:Space E),0)∈(T0 (basis E) (vectorRaw Γ C T p v a)).closure.graph := by
  rw [native_source_eq] at hG hB
  have hScalar := gaussian_scalar_closed_zero Γ C T (gaussian p) v rfl ψ hG
  refine ⟨hScalar,?_⟩
  have hESA := actual_original_vector_gauss_esa Γ C T p v c hκ hc spectral nelson
  have hV := joint_strong_square Γ C T p v ψ hG hB hESA
  have hfull := incl_closed_graph Γ (vectorSquare Γ C T p v)
    (fun g=>vectorSquare_invariant Γ C T p v g) (ψ,0) hV
  have hh : ((ψ:Space E),0)∈(T0 (basis E) (vectorSquare Γ C T p v)).closure.graph := by
    simpa [inclPair] using hfull
  let W : Fin 3→Word (basis E) := fun a=>HLLNativeFiniteWords.scale (1/2) (vectorRaw Γ C T p v a)
  have hsq : HLLClosedVectorColumnZero.square (basis E) W=vectorSquare Γ C T p v :=
    half_square (vectorRaw Γ C T p v)
  rw [←hsq] at hh
  intro a
  exact closed_scale_zero (basis E) (vectorRaw Γ C T p v a) (1/2) (by norm_num) _
    (closed_square_zero (basis E) W _ hh a)

#print axioms original_joint_closed_components
end
end LQG.Canonical.HLLOriginalJointVectorKernel

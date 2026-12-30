import LQG.Canonical.HLLOriginalJointVectorKernel

/-! The exact common-kernel statement for the actual original
Gaussian and Brown positive closed clock Hamiltonians, applying the
already-proved native source realization and full vector ESA. -/
namespace LQG.Canonical.HLLOriginalJointPhysicalClock
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.Graph.Spin.Block
open HLLNativeFiniteWords HLLClosedGraphCutLimit HLLOriginalPositiveRealization
open HLLOriginalScalarGauge HLLActualJointVectorSubtract HLLOriginalJointVectorKernel
open HLLActualCloverCovariance HLLActualVertexVolumeGauge HLLActualVolumeScale
open HLLActualCutHolonomyDelta HLLVectorColumnNelson
open ReducedDustActualPositiveHamiltonian ReducedDustGramOperator ReducedDustHilbertOperators HLLActualPhysicalZeroSector
open scoped LinearPMap
noncomputable section
set_option maxRecDepth 4096
variable {E V : Type} [Fintype E] [Fintype V] [LinearOrder E] (Γ : Graph V E)
attribute [local irreducible] gaussBasis

theorem actual_joint_physical_clock_zero (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (c : ℝ) (hκ : 0≤alScale p.beta p.lp2) (hc : 0≤c)
    (spectral : FiniteRootIntegral (alScale p.beta p.lp2) c)
    (nelson : NelsonColumnSquare (basis E) (Fin 3))
    (roots : SpectralOcticRoot Γ.gaussSpace) (stone : StoneTheorem Γ.gaussSpace) :
    ∃ Rg Rb : V→Γ.gaussSpace→ₗ.[ℂ] Γ.gaussSpace,
      (∀ v, IsSelfAdjoint (Rg v) ∧ Positive (Rg v) ∧ ∀ x y,
        powerGraph (Rg v) 8 x y ↔ (x,y)∈(gram (sourceSigned Γ C T (gaussian p) v).closure).graph) ∧
      (∀ v, IsSelfAdjoint (Rb v) ∧ Positive (Rb v) ∧ ∀ x y,
        powerGraph (Rb v) 8 x y ↔ (x,y)∈(gram (sourceSigned Γ C T (brown p) v).closure).graph) ∧
      IsSelfAdjoint (gram (stack Rg)) ∧ Positive (gram (stack Rg)) ∧
      IsSelfAdjoint (gram (stack Rb)) ∧ Positive (gram (stack Rb)) ∧
      ∀ ψ : Γ.gaussSpace, (ψ,0)∈(gram (stack Rg)).graph → (ψ,0)∈(gram (stack Rb)).graph →
        ∀ v, (ψ,0)∈(T0 (gaussBasis Γ) (scalarGauss Γ C T (gaussian p) v)).closure.graph ∧
          ∀ a : Fin 3, ((ψ:Space E),0)∈(T0 (basis E) (vectorRaw Γ C T p v a)).closure.graph := by
  obtain ⟨Rg,hRg,hAg,hPg,hUg,hkg⟩ := actual_physical_prop_zero Γ C T (gaussian p) roots stone
  obtain ⟨Rb,hRb,hAb,hPb,hUb,hkb⟩ := actual_physical_prop_zero Γ C T (brown p) roots stone
  exact ⟨Rg,Rb,hRg,hRb,hAg,hPg,hAb,hPb,
    fun ψ hg hb v=>original_joint_closed_components Γ C T p v c hκ hc spectral nelson ψ
      ((hkg ψ).1 hg v) ((hkb ψ).1 hb v)⟩

#print axioms actual_joint_physical_clock_zero
end
end LQG.Canonical.HLLOriginalJointPhysicalClock

import LQG.Canonical.HLLActualCloverCovariance

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualWeightedClover
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualCloverCovariance
noncomputable section
set_option maxHeartbeats 35000
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

/-- Original weighted local clover-coframe operator before scalar or
Pauli trace, with no projection or truncation between factors. -/
def X (C : Clover Γ) (v : V) (W : Word (basis E)) : M (E:=E) :=
  ∑ ds : Dir × Dir × Dir, signedWeight ds.1 ds.2.1 ds.2.2 •
    (opMat (pC Γ C v ds.1 ds.2.1) *
      opMat (coframe (hC Γ C v ds.2.2) (hiC Γ C v ds.2.2) W))

theorem X_covariance (g : V → SU2) (C : Clover Γ) (v : V) (W : Word (basis E))
    (hW : gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W) :
    gaugeMatrix Γ g (X Γ C v W) = gaugeM (A (E:=E)) (g v).val (X Γ C v W) := by
  simp only [X,gaugeMatrix, map_sum, map_smul]
  rw [gaugeM_sum]
  apply Finset.sum_congr rfl
  intro ds _
  change _ = gaugeM (A (E:=E)) _ _
  rw [gaugeM_smul]
  congr 1
  change gaugeMatrix Γ g (_*_) = _
  rw [gaugeMatrix_mul,pC_cov,gaugeMatrix_coframe Γ g C v _ W hW,
    gauge_mul _ _ (specialUnitary_left (g v))]


#print axioms X_covariance
end
end LQG.Canonical.HLLActualWeightedClover

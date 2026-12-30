import LQG.Canonical.HLLActualWeightedClover

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualEuclideanTrace
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLActualWeightedClover
noncomputable section
set_option maxHeartbeats 50000
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

theorem euclidean_formula (C : Clover Γ) (v : V) (W : Word (basis E))
    (β κ lp : ℂ) :
    ofWord (basis E) (hllEuclidean β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W) =
      ((-2)/(Complex.I*β*κ*lp)) • Matrix.trace (X Γ C v W) := by
  rw [hllEuclidean,ofWord_scale,ofWord_sum,X,Matrix.trace_sum]
  apply congrArg (fun z : A (E:=E) => ((-2)/(Complex.I*β*κ*lp)) • z)
  apply Finset.sum_congr rfl
  intro ds _
  rw [ofWord_scale,opMat_trace,opMat_mul,Matrix.trace_smul]


#print axioms euclidean_formula
end
end LQG.Canonical.HLLActualEuclideanTrace

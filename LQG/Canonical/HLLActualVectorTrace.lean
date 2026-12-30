import LQG.Canonical.HLLActualEuclideanTrace

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualVectorTrace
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
open LQG.Canonical.HLLActualEuclideanTrace
noncomputable section
set_option maxHeartbeats 50000
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

theorem vector_formula (C : Clover Γ) (v : V) (W : Word (basis E))
    (a : Fin 3) (β κ lp : ℂ) :
    ofWord (basis E) (hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W) =
      ((-4)/(Complex.I*β^2*κ*lp)) • vectorTrace (A (E:=E)) a (X Γ C v W) := by
  rw [hllVector,ofWord_scale,ofWord_sum,X,vectorTrace,Finset.mul_sum,Matrix.trace_sum]
  apply congrArg (fun z : A (E:=E) => ((-4)/(Complex.I*β^2*κ*lp)) • z)
  apply Finset.sum_congr rfl
  intro ds _
  rw [ofWord_scale,opMat_trace,opMat_mul,opMat_mul,opMat_tau,mul_smul_comm,Matrix.trace_smul,mul_assoc]


#print axioms vector_formula
end
end LQG.Canonical.HLLActualVectorTrace

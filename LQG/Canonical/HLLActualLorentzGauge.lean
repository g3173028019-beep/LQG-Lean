import LQG.Canonical.HLLActualEuclideanVectorGauge

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualLorentzGauge
open Set MeasureTheory
open scoped Matrix InnerProductSpace BigOperators
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLGaugeMatrixAlgebra
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLActualEuclideanVectorGauge
noncomputable section
set_option maxHeartbeats 20000
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

def fixedWord (g : V → SU2) (W : Word (basis E)) : Prop :=
    gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W

theorem fixed_scale (g : V → SU2) (c : ℂ) (W : Word (basis E)) (h : fixedWord Γ g W) :
    fixedWord Γ g (LQG.Canonical.HLLNativeFiniteWords.scale c W) := by
  unfold fixedWord at *
  rw [ofWord_scale,map_smul,h]

theorem fixed_sum (g : V → SU2) {I : Type*} [Fintype I] (W : I → Word (basis E))
    (h : ∀ i,fixedWord Γ g (W i)) : fixedWord Γ g (sumW W) := by
  unfold fixedWord at *
  rw [ofWord_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem fixed_traceProduct3 (g : V → SU2) (v : V) (A₁ A₂ A₃ : WordMat (basis E))
    (h₁ : gaugeMatrix Γ g (opMat A₁) = gaugeM (A (E:=E)) (g v).val (opMat A₁))
    (h₂ : gaugeMatrix Γ g (opMat A₂) = gaugeM (A (E:=E)) (g v).val (opMat A₂))
    (h₃ : gaugeMatrix Γ g (opMat A₃) = gaugeM (A (E:=E)) (g v).val (opMat A₃)) :
    fixedWord Γ g (traceW (matMul (matMul A₁ A₂) A₃)) := by
  unfold fixedWord
  rw [opMat_trace,opMat_mul,opMat_mul,map_trace,
    gaugeMatrix_mul,gaugeMatrix_mul,h₁,h₂,h₃,
    ←gauge_mul _ _ (specialUnitary_left (g v)),←gauge_mul _ _ (specialUnitary_left (g v)),
    trace_gauge _ _ (specialUnitary_left (g v))]

theorem lorentz_invariance (g : V → SU2) (C : Clover Γ) (v : V)
    (K W : Word (basis E)) (hK : gaugeAlg Γ g (ofWord (basis E) K)=ofWord (basis E) K)
    (hW : gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W) (β κ lp : ℂ) :
    gaugeAlg Γ g (ofWord (basis E) (hllLorentz β κ lp (hC Γ C v) (hiC Γ C v) K W)) =
      ofWord (basis E) (hllLorentz β κ lp (hC Γ C v) (hiC Γ C v) K W) := by
  change fixedWord Γ g (hllLorentz β κ lp (hC Γ C v) (hiC Γ C v) K W)
  unfold hllLorentz
  apply fixed_scale
  apply fixed_sum
  intro ds
  apply fixed_scale
  exact fixed_traceProduct3 Γ g v _ _ _
    (gaugeMatrix_coframe Γ g C v ds.1 K hK)
    (gaugeMatrix_coframe Γ g C v ds.2.1 K hK)
    (gaugeMatrix_coframe Γ g C v ds.2.2 W hW)


#print axioms lorentz_invariance
end
end LQG.Canonical.HLLActualLorentzGauge

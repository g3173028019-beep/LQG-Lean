import LQG.Canonical.HLLActualVectorTrace

/-! Exact HLL Eqs. 31–35 assembled with genuine endpoint-typed graph
holonomy words. The three Pauli insertions are not separately gauge
invariant: their full operator Gram sum is. With the local original
volume invariant under the actual finite-graph Haar gauge action, the
whole Euclidean/Lorentzian/M-minus chain is proved to commute. -/
namespace LQG.Canonical.HLLActualEuclideanVectorGauge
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
open LQG.Canonical.HLLActualVectorTrace
noncomputable section
set_option maxHeartbeats 50000
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

theorem map_trace (g : V → SU2) (Y : M (E:=E)) :
    gaugeAlg Γ g (Matrix.trace Y) = Matrix.trace (gaugeMatrix Γ g Y) := by
  simp [Matrix.trace,gaugeMatrix,Matrix.diag_apply]

theorem map_vectorTrace (g : V → SU2) (a : Fin 3) (Y : M (E:=E)) :
    gaugeAlg Γ g (vectorTrace (A (E:=E)) a Y) =
      vectorTrace (A (E:=E)) a (gaugeMatrix Γ g Y) := by
  rw [vectorTrace,map_trace,gaugeMatrix_mul]
  have hh : gaugeMatrix Γ g (lift (A (E:=E)) (fun i j => tau a i j)) =
      lift (A (E:=E)) (fun i j => tau a i j) := by
    apply Matrix.ext
    intro i j
    exact (gaugeAlg Γ g).commutes (tau a i j)
  rw [hh]
  rfl

theorem euclidean_invariance (g : V → SU2) (C : Clover Γ) (v : V) (W : Word (basis E))
    (hW : gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W) (β κ lp : ℂ) :
    gaugeAlg Γ g (ofWord (basis E) (hllEuclidean β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W)) =
      ofWord (basis E) (hllEuclidean β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W) := by
  rw [euclidean_formula,map_smul,map_trace,X_covariance Γ g C v W hW,
    trace_gauge _ _ (specialUnitary_left (g v))]

theorem gram_trace_invariant (g : V → SU2) (v : V) (D : Fin 3 → Word (basis E))
    (c : ℂ) (Y : M (E:=E))
    (hd : ∀ a, ofWord (basis E) (D a) = c • vectorTrace (A (E:=E)) a Y)
    (hx : gaugeMatrix Γ g Y = gaugeM (A (E:=E)) (g v).val Y) :
    gaugeAlg Γ g (ofWord (basis E) (sumW (fun a : Fin 3 => comp (adj (D a)) (D a)))) =
      ofWord (basis E) (sumW (fun a : Fin 3 => comp (adj (D a)) (D a))) := by
  have hh : ofWord (basis E) (sumW (fun a : Fin 3 => comp (adj (D a)) (D a))) =
      (star c*c) • (∑ a : Fin 3, gram (A (E:=E)) (vectorTrace (A (E:=E)) a Y)) := by
    rw [ofWord_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ofWord_comp,ofWord_star,hd,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl
  change gaugeAlg Γ g (ofWord (basis E) (sumW (fun a : Fin 3 => comp (adj (D a)) (D a)))) = _
  rw [hh,map_smul,map_sum]
  apply congrArg (fun z : A (E:=E) => (star c*c) • z)
  calc
    _ = ∑ a : Fin 3, gram (A (E:=E)) (vectorTrace (A (E:=E)) a
        (gaugeM (A (E:=E)) (g v).val Y)) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold gram
      rw [map_mul,gaugeAlg_star,map_vectorTrace,hx]
    _ = _ := vector_gram_covariance _ _ (specialUnitary_left (g v)) _

/-- The original complete vector Gram invariant, with exact HLL
imaginary prefactors and actual X covariance. -/
theorem vector_square_invariance (g : V → SU2) (C : Clover Γ) (v : V) (W : Word (basis E))
    (hW : gaugeAlg Γ g (ofWord (basis E) W) = ofWord (basis E) W) (β κ lp : ℂ) :
    gaugeAlg Γ g (ofWord (basis E) (sumW (fun a : Fin 3 =>
      comp (adj (hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W))
        (hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W)))) =
      ofWord (basis E) (sumW (fun a : Fin 3 =>
        comp (adj (hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W))
          (hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W))) :=
  gram_trace_invariant Γ g v
    (fun a => hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W)
    ((-4)/(Complex.I*β^2*κ*lp)) (X Γ C v W)
    (fun a => vector_formula Γ C v W a β κ lp) (X_covariance Γ g C v W hW)


#print axioms vector_square_invariance
end
end LQG.Canonical.HLLActualEuclideanVectorGauge

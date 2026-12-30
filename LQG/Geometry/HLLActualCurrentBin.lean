import LQG.Geometry.HLLActualCurrentMeter
import LQG.Geometry.HLLActualGramMeasurement

/-! The current meter bins are spectral bins of its exact finite
physical Gauss block, not independent scalar-color measurements. -/
namespace LQG.Geometry.HLLActualCurrentBin
open Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.Block LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualSpinCutProjection
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLOriginalPositiveRealization LQG.Canonical.HLLRectangularResolvent
open LQG.Geometry.HLLActualCurrentMeter LQG.Geometry.HLLActualGramMeasurement
open LQG.Geometry.HLLChronologicalMeasurement
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
attribute [local instance] Classical.decEq
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)

abbrev CapIndex (N : ℕ) := {i : Index Γ // gaussCap Γ i≤N}
instance capFintype (N : ℕ) : Fintype (CapIndex Γ N) :=
  (gaussCap_finite Γ N).fintype

def matrixOfOp {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H→L[ℂ] H) (b : I→H) : Matrix I I ℂ := Matrix.of (fun i j=>inner ℂ (b i) (A (b j)))

/-- Literal matrix of the actual finite-rank physical current operator
on its orthonormal normalized Gauss-cap basis. -/
def currentMatrix (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (N : ℕ) :
    Matrix (CapIndex Γ N) (CapIndex Γ N) ℂ :=
  matrixOfOp (cappedCurrent Γ C T p v s ς μ c r i N) (fun a : CapIndex Γ N=>gaussBasis Γ a.val)

private theorem matrixHerm {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H→L[ℂ] H) (hA : IsSelfAdjoint A) (b : I→H) :
    (matrixOfOp A b).IsHermitian := by
  have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  ext i j
  change star (inner ℂ (b j) (A (b i))) = inner ℂ (b i) (A (b j))
  exact (inner_conj_symm (A (b i)) (b j)).trans (hh _ _)

theorem currentMatrixHerm (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (N : ℕ) :
    (currentMatrix Γ C T p v s ς μ c r i N).IsHermitian :=
  matrixHerm (cappedCurrent Γ C T p v s ς μ c r i N)
    (cappedCurrent_selfAdjoint Γ C T p v s ς μ c r i N) (fun a : CapIndex Γ N => gaussBasis Γ a.val)


/-- The spectral concentration inequality is specialized to the exact
original current matrix, including its physical adjoint and cap. It
does not apply an unbounded primitive to the norm-small evolved packet
error. -/
theorem actualCurrentBin (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (N : ℕ)
    (a d : ℝ) (hd : 0<d)
    (U : EuclideanSpace ℂ (CapIndex Γ N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CapIndex Γ N))
    (φ : EuclideanSpace ℂ (CapIndex Γ N)) :
    d^2*‖good (chronologicalBin (currentMatrix Γ C T p v s ς μ c r i N) a d U) φ-φ‖^2 ≤
      ‖action (currentMatrix Γ C T p v s ς μ c r i N) φ-(a:ℂ) • φ‖^2 :=
  actual_bin_bad_square _ (currentMatrixHerm Γ C T p v s ς μ c r i N) a d hd U φ

#print axioms currentMatrixHerm
#print axioms actualCurrentBin
end
end LQG.Geometry.HLLActualCurrentBin

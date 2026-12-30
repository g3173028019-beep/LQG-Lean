import LQG.SpinFoam.RepairMagneticHilbertSchmidt
import LQG.SpinFoam.CompressedCartan
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The actual finite magnetic CP¹ carrier and its sewn trace pairing.
The matrix comes from the original coherent ray projection, rather
than identifying an unrelated scalar envelope with a transfer. -/
namespace LQG.SpinFoam.Magnetic
open Finset Complex Matrix MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section

abbrev magneticMatrix (γ r : ℝ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  boostMatrix γ r n

/-- Actual symmetric Cartan CP¹ projection, in its normalized
magnetic matrix convention from magnetic_reconstruction. -/
theorem original_matrix_face (γ r : ℝ) (n : ℕ) (ξ η : Spinor) :
    ((n:ℂ)+1)*(∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z)=
      (Real.pi:ℂ)*(∑ k : Fin (n+1),
        polarMonomial n k ξ (antipode η)*magneticMatrix γ r n k k) := by
  unfold magneticMatrix boostMatrix
  simp only [Matrix.diagonal_apply_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>polarMonomial n k ξ (antipode η)*magneticTransfer γ r n k)]
  exact magnetic_reconstruction γ r n ξ η

def hsNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (T : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (∑ i : ι,∑ j : κ,‖T i j‖^2)

theorem magneticMatrix_HS (γ r : ℝ) (n : ℕ) :
    hsNorm (magneticMatrix γ r n)=magneticHS γ r n := by
  unfold hsNorm magneticMatrix boostMatrix magneticHS
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.diagonal_apply, h.symm]
  · simp

/-- Exact closed magnetic return on a normalized common carrier. -/
theorem actual_pair_trace (γ r s : ℝ) (n : ℕ) :
    Matrix.trace ((magneticMatrix γ r n)ᴴ * magneticMatrix γ s n)=
      ∑ k ∈ range (n+1),conj (magneticTransfer γ r n k)*magneticTransfer γ s n k := by
  unfold magneticMatrix boostMatrix
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  change (∑ i : Fin (n+1),conj (magneticTransfer γ r n i)*magneticTransfer γ s n i)=_
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => conj (magneticTransfer γ r n k)*magneticTransfer γ s n k)]

theorem actual_pair_trace_bound (γ r s : ℝ) (n : ℕ) :
    ‖Matrix.trace ((magneticMatrix γ r n)ᴴ * magneticMatrix γ s n)‖≤
      hsNorm (magneticMatrix γ r n)*hsNorm (magneticMatrix γ s n) := by
  rw [actual_pair_trace,magneticMatrix_HS,magneticMatrix_HS]
  calc
    _ ≤ ∑ k ∈ range (n+1),‖conj (magneticTransfer γ r n k)*magneticTransfer γ s n k‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ range (n+1),‖magneticTransfer γ r n k‖*‖magneticTransfer γ s n k‖ := by
      simp only [norm_mul,norm_conj]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The genuine two-copy normalized magnetic return inherits the
collision-safe product envelope, uniformly over their common spin. -/
theorem actual_pair_spherical (γ : ℝ) {r s : ℝ} (hr : 0<r) (hs : 0<s) (n : ℕ) :
    ‖Matrix.trace ((magneticMatrix γ r n)ᴴ * magneticMatrix γ s n)‖ ≤
      ((32*(1+Real.cosh 1))*phiRadial (2*r)*(1+if 2*r≤1 then 1/(2*r) else 0)) *
      ((32*(1+Real.cosh 1))*phiRadial (2*s)*(1+if 2*s≤1 then 1/(2*s) else 0)) := by
  apply (actual_pair_trace_bound γ r s n).trans
  rw [magneticMatrix_HS,magneticMatrix_HS]
  apply mul_le_mul (actual_HS_spherical_envelope γ hr n) (actual_HS_spherical_envelope γ hs n)
    (Real.sqrt_nonneg _)
  apply (Real.sqrt_nonneg _).trans (actual_HS_spherical_envelope γ hr n)

#print axioms original_matrix_face
#print axioms magneticMatrix_HS
#print axioms actual_pair_trace_bound
#print axioms actual_pair_spherical
end
end LQG.SpinFoam.Magnetic

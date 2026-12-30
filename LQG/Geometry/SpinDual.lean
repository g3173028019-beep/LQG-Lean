import LQG.Geometry.SpinParity
import LQG.Continuum.MatrixConjugacy

namespace LQG.Geometry.SpinDual
noncomputable section
open Matrix Finset
open Lightlike.SU2
open LQG.Continuum.MatrixClass
open LQG.Geometry.SpinParity

/-- Fundamental invariant skew form, mapping the incoming conjugate
representation to the all-outgoing convention. -/
def epsilon : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]

theorem epsilon_intertwines (g : Lightlike.SU2) :
    g.val * epsilon = epsilon * g.val.map (starRingEnd ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epsilon,Matrix.mul_apply,Fin.sum_univ_two,Matrix.map_apply,
      su2_apply_one_one g,su2_apply_one_zero g,Complex.conj_conj]

theorem epsilon_unitary_left : epsilonᴴ * epsilon = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [epsilon,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]

theorem epsilon_unitary_right : epsilon * epsilonᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [epsilon,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]

theorem kron_conj (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron n A).map (starRingEnd ℂ) = kron n (A.map (starRingEnd ℂ)) := by
  ext s t
  change starRingEnd ℂ (kron n A s t)=_
  simp only [kron_apply,map_prod,Matrix.map_apply]

theorem spinMat_conj (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinMat n A).map (starRingEnd ℂ)=spinMat n (A.map (starRingEnd ℂ)) := by
  simp only [spinMat,Matrix.map_mul,emb_conj,embH_conj,kron_conj]

def convertDual (n : ℕ) := spinMat n epsilon

theorem arbitrary_dual (n : ℕ) (g : Lightlike.SU2) :
    spinMat n g.val * convertDual n = convertDual n * (spinMat n g.val).map (starRingEnd ℂ) := by
  simp only [convertDual,spinMat_conj,←spinMat_mul,epsilon_intertwines]

theorem dual_unitary_left (n : ℕ) : (convertDual n)ᴴ * convertDual n=1 := by
  simp only [convertDual,spinMat_conjTranspose,←spinMat_mul,epsilon_unitary_left,spinMat_one]

theorem dual_unitary_right (n : ℕ) : convertDual n * (convertDual n)ᴴ=1 := by
  simp only [convertDual,spinMat_conjTranspose,←spinMat_mul,epsilon_unitary_right,spinMat_one]

#print axioms epsilon_intertwines
#print axioms spinMat_conj
#print axioms arbitrary_dual
#print axioms dual_unitary_left
#print axioms dual_unitary_right
end
end LQG.Geometry.SpinDual

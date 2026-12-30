import LQG.Kinematics.HaarRefinement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Haar orthogonality of the spin-1/2 edge coefficients, evaluated directly
using left/right diagonal rotations, the Weyl element and exact unitarity. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory
open Complex Matrix
private def Tm : Matrix (Fin 2) (Fin 2) ℂ := !![I, 0; 0, -I]
private def Jm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private def cartanTurn : SU2 := ⟨Tm, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Tm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  · simp [Tm, Matrix.det_fin_two]⟩

private def weylTurn : SU2 := ⟨Jm, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Jm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  · simp [Jm, Matrix.det_fin_two]⟩

private def phase : Fin 2 → ℂ := ![I,-I]
private theorem tor_left (U : SU2) (i j : Fin 2) :
    (cartanTurn * U).val i j = phase i * U.val i j := by
  change (Tm * U.val) i j = _
  fin_cases i <;> simp [Tm, phase, Matrix.mul_apply, Fin.sum_univ_two]

private theorem tor_right (U : SU2) (i j : Fin 2) :
    (U * cartanTurn).val i j = U.val i j * phase j := by
  change (U.val * Tm) i j = _
  fin_cases j <;> simp [Tm, phase, Matrix.mul_apply, Fin.sum_univ_two]

private theorem weyl_zero (U : SU2) (i : Fin 2) :
    (U * weylTurn).val i 0 = -U.val i 1 := by
  change (U.val * Jm) i _ = _
  simp [Jm, Matrix.mul_apply, Fin.sum_univ_two]

def fundamentalMoment (i j k l : Fin 2) : ℂ :=
  ∫ U : SU2, star (U.val i j) * U.val k l ∂H

private theorem left_phase (i j k l : Fin 2) :
    (star (phase i) * phase k) * fundamentalMoment i j k l = fundamentalMoment i j k l := by
  calc
    _ = ∫ U : SU2, (star (phase i) * phase k) * (star (U.val i j) * U.val k l) ∂H :=
      (integral_const_mul _ _).symm
    _ = ∫ U : SU2, star ((cartanTurn * U).val i j) * (cartanTurn * U).val k l ∂H := by
      congr 1; funext U; rw [tor_left, tor_left, star_mul]; ring
    _ = _ := integral_mul_left_eq_self (μ := H) (fun U : SU2 => star (U.val i j) * U.val k l) _

private theorem right_phase (i j k l : Fin 2) :
    (star (phase j) * phase l) * fundamentalMoment i j k l = fundamentalMoment i j k l := by
  calc
    _ = ∫ U : SU2, (star (phase j) * phase l) * (star (U.val i j) * U.val k l) ∂H :=
      (integral_const_mul _ _).symm
    _ = ∫ U : SU2, star ((U * cartanTurn).val i j) * (U * cartanTurn).val k l ∂H := by
      congr 1; funext U; rw [tor_right, tor_right, star_mul]; ring
    _ = _ := integral_mul_right_eq_self (μ := H) (fun U : SU2 => star (U.val i j) * U.val k l) _

private theorem opposite_phase {i k : Fin 2} (h : i ≠ k) :
    star (phase i) * phase k = -1 := by
  fin_cases i <;> fin_cases k <;> simp_all [phase]

private theorem row_off (i j k l : Fin 2) (h : i ≠ k) : fundamentalMoment i j k l = 0 := by
  have a := left_phase i j k l
  rw [opposite_phase h, neg_one_mul] at a
  linear_combination (-1/2 : ℂ) * a

private theorem col_off (i j k l : Fin 2) (h : j ≠ l) : fundamentalMoment i j k l = 0 := by
  have a := right_phase i j k l
  rw [opposite_phase h, neg_one_mul] at a
  linear_combination (-1/2 : ℂ) * a

private theorem exchange (i : Fin 2) :
    fundamentalMoment i 1 i 1 = fundamentalMoment i 0 i 0 := by
  have h := integral_mul_right_eq_self (μ := H)
    (fun U : SU2 => star (U.val i 0) * U.val i 0) weylTurn
  simpa [fundamentalMoment, weyl_zero] using h

private theorem row_norm (U : SU2) (i : Fin 2) :
    star (U.val i 0) * U.val i 0 + star (U.val i 1) * U.val i 1 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i)
    (Matrix.mem_unitaryGroup_iff.mp U.property.1)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, mul_comm] using h

private theorem entry_integrable (i j : Fin 2) :
    Integrable (fun U : SU2 => star (U.val i j) * U.val i j) H := by
  have h : Continuous (fun U : SU2 => U.val i j) := continuous_subtypeVal.matrix_elem i j
  exact (h.star.mul h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_moment (i j : Fin 2) : fundamentalMoment i j i j = 1/2 := by
  have h : fundamentalMoment i 0 i 0 + fundamentalMoment i 1 i 1 = 1 := by
    unfold fundamentalMoment
    rw [← integral_add (entry_integrable i 0) (entry_integrable i 1)]
    simp only [row_norm]; simp
  rw [exchange i] at h
  fin_cases j
  · change fundamentalMoment i 0 i 0 = 1/2
    linear_combination (1/2 : ℂ) * h
  · change fundamentalMoment i 1 i 1 = 1/2
    rw [exchange i]; linear_combination (1/2 : ℂ) * h

/-- The 2x2 defining representation's four Haar coefficients have squared
norm 1/2 and are pairwise orthogonal; the 1/2 is fixed, not an input. -/
theorem fundamental_schur (i j k l : Fin 2) :
    fundamentalMoment i j k l = if i = k ∧ j = l then 1/2 else 0 := by
  by_cases r : i = k
  · subst k; by_cases c : j = l
    · subst l; simpa using norm_moment i j
    · simpa [c] using col_off i j i l c
  · simpa [r] using row_off i j k l r

#print axioms fundamental_schur
end LQG.Kinematics.Graph

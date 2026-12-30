import LQG.Kinematics.FundamentalSchur
import Mathlib.MeasureTheory.Integral.Pi

/-! Tensor coefficients on independent graph edges for the spin-1/2 sector
and the gauge-invariant one-loop character, with exact Haar normalization. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory Matrix
variable {E : Type*} [Fintype E]

def edgeWord (i j : E → Fin 2) (U : E → SU2) : ℂ :=
  ∏ e, (U e).val (i e) (j e)

theorem graph_fundamental_inner (i j k l : E → Fin 2) :
    (∫ U, star (edgeWord i j U) * edgeWord k l U ∂graphHaar E) =
      if i = k ∧ j = l then (1/2 : ℂ) ^ Fintype.card E else 0 := by
  classical
  calc
    _ = ∫ U, ∏ e, star ((U e).val (i e) (j e)) * (U e).val (k e) (l e) ∂graphHaar E := by
      congr 1; funext U
      simp [edgeWord, Finset.prod_mul_distrib]
    _ = ∏ e, fundamentalMoment (i e) (j e) (k e) (l e) :=
      integral_fintype_prod_eq_prod (fun e (U : SU2) => star (U.val (i e) (j e)) * U.val (k e) (l e))
    _ = _ := by
      simp_rw [fundamental_schur]
      by_cases h : i = k ∧ j = l
      · obtain ⟨rfl,rfl⟩ := h; simp
      · obtain ⟨e,he⟩ : ∃ e, ¬(i e = k e ∧ j e = l e) := by
          by_contra! H
          exact h ⟨funext (fun e => (H e).1), funext (fun e => (H e).2)⟩
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

/-- The trace in the defining representation as a class function on one loop. -/
def halfCharacter (U : SU2) : ℂ := U.val.trace

private theorem pair_integrable (i j k l : Fin 2) :
    Integrable (fun U : SU2 => star (U.val i j) * U.val k l) H :=
  (((continuous_subtypeVal.matrix_elem i j).star.mul
      (continuous_subtypeVal.matrix_elem k l))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem halfCharacter_haar_norm :
    (∫ U, star (halfCharacter U) * halfCharacter U ∂H) = 1 := by
  let C (i k : Fin 2) (U : SU2) := star (U.val i i) * U.val k k
  have m (i k : Fin 2) : Integrable (C i k) H := pair_integrable _ _ _ _
  have val (i k : Fin 2) : ∫ U, C i k U ∂H = if i = k then 1/2 else 0 := by
    simpa [C, fundamentalMoment] using fundamental_schur i i k k
  calc
    _ = ∫ U, ((C 0 0 U + C 0 1 U) + (C 1 0 U + C 1 1 U)) ∂H := by
      congr 1; funext U; simp [C, halfCharacter, Matrix.trace, Fin.sum_univ_two]; ring
    _ = _ := by
      calc
        _ = (∫ U, C 0 0 U + C 0 1 U ∂H) + (∫ U, C 1 0 U + C 1 1 U ∂H) :=
          integral_add ((m 0 0).add (m 0 1)) ((m 1 0).add (m 1 1))
        _ = _ := by
          rw [integral_add (m 0 0) (m 0 1), integral_add (m 1 0) (m 1 1)]
          norm_num [val]

#print axioms graph_fundamental_inner
#print axioms halfCharacter_haar_norm
end LQG.Kinematics.Graph

import LQG.SpinFoam.MelonForbiddenMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Geometric attachment of the exact forbidden-region witness:
the four cycle sides and two diagonals cannot be Euclidean lengths
in any finite-dimensional Euclidean space. The argument uses the
actual sum-of-squares identity, not a fitted Cayley-Menger sign. -/
namespace LQG.SpinFoam.BulkParity
open Finset
noncomputable section

def euclideanSq {D : ℕ} (x y : Fin D→ℝ) : ℝ := ∑i,(x i-y i)^2

lemma quadrilateral_identity {D : ℕ} (a b c d : Fin D→ℝ) :
    euclideanSq a b+euclideanSq b c+euclideanSq c d+euclideanSq d a =
      euclideanSq a c+euclideanSq b d+∑i,(a i+c i-b i-d i)^2 := by
  unfold euclideanSq
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def realizes (n : Labels) (x : Fin 4→Fin 3→ℝ) : Prop :=
  euclideanSq (x 0) (x 1)=(n.l01:ℝ)^2 ∧
  euclideanSq (x 0) (x 2)=(n.l02:ℝ)^2 ∧
  euclideanSq (x 0) (x 3)=(n.l03:ℝ)^2 ∧
  euclideanSq (x 1) (x 2)=(n.l12:ℝ)^2 ∧
  euclideanSq (x 1) (x 3)=(n.l13:ℝ)^2 ∧
  euclideanSq (x 2) (x 3)=(n.l23:ℝ)^2

lemma euclideanSq_comm {D : ℕ} (a b : Fin D→ℝ) :
    euclideanSq a b=euclideanSq b a := by
  unfold euclideanSq;apply sum_congr rfl;intro i _;ring

theorem envelope_metric_failure (m : ℕ) (h : 0<m) :
    ¬∃ x : Fin 4→Fin 3→ℝ, realizes (forbiddenDistances m) x := by
  rintro ⟨x,hx⟩
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := hx
  have H := quadrilateral_identity (x 0) (x 1) (x 2) (x 3)
  rw [euclideanSq_comm (x 3) (x 0),h01,h12,h23,h03,h02,h13] at H
  have S : 0≤∑i,(x 0 i+x 2 i-x 1 i-x 3 i)^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have E := diagonal_obstruction m h
  have T : (sideSqSum (forbiddenDistances m):ℝ)<(diagonalSqSum (forbiddenDistances m):ℝ) := by exact_mod_cast E
  simp only [sideSqSum,diagonalSqSum,Nat.cast_add,Nat.cast_mul,←pow_two] at T
  linarith

#print axioms envelope_metric_failure
end
end LQG.SpinFoam.BulkParity

import LQG.Kinematics.SpinHaarTwirl
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite-graph orthogonality for every symmetric-power SU(2) irrep. No
thermodynamic limit, continuuum constraints or basis completeness are assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin
open MeasureTheory
open scoped Matrix

theorem conjugate_single {m n : ℕ} (p : I m) (q : I n) (g : SU2) (i : I m) (k : I n) :
    conjugate (Matrix.single p q 1) g i k = D m g i p * star (D n g k q) := by
  rw [conjugate,Matrix.mul_apply,Finset.sum_eq_single q]
  · simp [Matrix.conjTranspose_apply]
  · intro a _ ha
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ha,zero_mul]
  · simp

def moment {m n : ℕ} (i p : I m) (k q : I n) : ℂ :=
  ∫ u, D m u i p * star (D n u k q) ∂H

theorem moment_twirl {m n : ℕ} (i p : I m) (k q : I n) :
    moment i p k q = twirl (Matrix.single p q (1 : ℂ)) i k := by
  unfold twirl mean moment
  simp only [Matrix.of_apply,conjugate_single]

theorem schur_same {n : ℕ} (i p k q : I n) :
    moment i p k q = if i = k ∧ p = q then (n+1 : ℂ)⁻¹ else 0 := by
  rw [moment_twirl,twirl_diagonal]
  by_cases h : p = q <;> by_cases h' : i = k <;>
    simp [h,h',Matrix.one_apply,Matrix.smul_apply,Matrix.trace_single_eq_of_ne]

theorem schur_distinct {m n : ℕ} (hmn : m ≠ n) (i p : I m) (k q : I n) :
    moment i p k q = 0 := by rw [moment_twirl,twirl_off _ hmn]; rfl

/-- A one-edge spin label and magnetic indices on both endpoints. -/
structure Label where
  twiceJ : ℕ
  src : I twiceJ
  tgt : I twiceJ
deriving DecidableEq

def coefficient (s : Label) (u : SU2) : ℂ := D s.twiceJ u s.src s.tgt
theorem schur_label (s t : Label) :
    (∫ u, coefficient s u * star (coefficient t u) ∂H) =
      if s = t then (s.twiceJ + 1 : ℂ)⁻¹ else 0 := by
  obtain ⟨m,i,j⟩ := s
  obtain ⟨n,k,l⟩ := t
  by_cases h : m=n
  · subst n
    simpa [coefficient, moment, Label.mk.injEq] using schur_same i j k l
  · rw [if_neg (fun e => h (congrArg Label.twiceJ e))]
    exact schur_distinct h i j k l

variable {E : Type*} [Fintype E]
def tensorCoefficient (s : E → Label) (U : E → SU2) : ℂ :=
  ∏ e, coefficient (s e) (U e)

theorem graph_schur (s t : E → Label) :
    (∫ U, tensorCoefficient s U * star (tensorCoefficient t U) ∂graphHaar E) =
      if s = t then ∏ e, ((s e).twiceJ + 1 : ℂ)⁻¹ else 0 := by
  classical
  calc
    _ = ∫ U, ∏ e, coefficient (s e) (U e) * star (coefficient (t e) (U e)) ∂graphHaar E := by
      congr 1; funext U
      simp [tensorCoefficient,Finset.prod_mul_distrib]
    _ = ∏ e, ∫ u : SU2, coefficient (s e) u * star (coefficient (t e) u) ∂H :=
      integral_fintype_prod_eq_prod (fun e (u : SU2) => coefficient (s e) u * star (coefficient (t e) u))
    _ = _ := by
      simp_rw [schur_label]
      by_cases h : s = t
      · subst t; simp
      · rw [if_neg h]; obtain ⟨e,he⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

#print axioms schur_same
#print axioms schur_distinct
#print axioms graph_schur
end LQG.Kinematics.Graph.Spin

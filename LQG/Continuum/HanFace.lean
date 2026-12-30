import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

/-! M. Han, arXiv:2612.40411v1, Eqs. (2), (4), (6).
Exact finite-cutoff zero-boost face character as a polynomial in x = cos(theta/2).
No condensation, Wick rotation, continuum dynamics or semiclassical limit is assumed. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace LQG.Continuum.HanFace

def cas (k : ℕ) : ℕ := k * (k+2)
def strand (l : ℝ) (k : ℕ) : ℝ[X] := C (l * (k+1)) * Chebyshev.U ℝ k

/-- This is the unnormalized SU(2) class character, not just a Casimir label. -/
theorem class_character (k : ℕ) (t : ℝ) :
    (Chebyshev.U ℝ k).eval (Real.cos t) * Real.sin t =
      Real.sin (((k : ℝ) + 1) * t) := by
  simpa using Chebyshev.U_real_cos t (k : ℤ)

def Jet (p : ℝ[X]) (e : ℝ) : Prop := 3 * p.derivative.eval 1 = p.eval 1 * e

theorem strand_jet (l : ℝ) (k : ℕ) : Jet (strand l k) (cas k) := by
  have h := Chebyshev.iterate_derivative_U_eval_one_recurrence (R := ℝ) (k : ℤ) 0
  norm_num [Chebyshev.U_eval_one] at h
  unfold Jet strand
  simp [Polynomial.derivative_mul, Chebyshev.U_eval_one, cas]
  linear_combination (l*((k:ℝ)+1)) * h

theorem jet_one : Jet 1 0 := by simp [Jet]
theorem jet_mul {p q : ℝ[X]} {e f : ℝ} (hp : Jet p e) (hq : Jet q f) :
    Jet (p*q) (e+f) := by
  unfold Jet at *
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_mul]
  linear_combination q.eval 1 * hp + p.eval 1 * hq

theorem jet_pow {p : ℝ[X]} {e : ℝ} (hp : Jet p e) (n : ℕ) :
    Jet (p^n) ((n : ℝ)*e) := by
  induction n with
  | zero => simpa using jet_one
  | succ n ih => simpa [pow_succ, add_mul] using jet_mul ih hp

theorem jet_prod {I : Type*} (s : Finset I) (p : I → ℝ[X]) (e : I → ℝ)
    (h : ∀ i ∈ s, Jet (p i) (e i)) : Jet (∏ i ∈ s, p i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jet_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact jet_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

abbrev Occupation (A : ℕ) := Fin A → Fin (A+1)
def energy {A : ℕ} (n : Occupation A) : ℕ :=
  ∑ i, (n i).val * cas (i.val+1)
def states (A : ℕ) : Finset (Occupation A) :=
  Finset.univ.filter (fun n => 0 < energy n ∧ energy n ≤ A)
def stack {A : ℕ} (l : ℝ) (n : Occupation A) : ℝ[X] :=
  ∏ i, (strand l (i.val+1)) ^ (n i).val
def face (l : ℝ) (A : ℕ) : ℝ[X] := ∑ n ∈ states A, stack l n
def weight {A : ℕ} (l : ℝ) (n : Occupation A) : ℝ :=
  ∏ i, (l * ((i.val : ℝ) + 2)^2) ^ (n i).val

theorem stack_jet {A : ℕ} (l : ℝ) (n : Occupation A) : Jet (stack l n) (energy n) := by
  unfold stack energy
  push_cast
  apply jet_prod
  intro i _
  exact jet_pow (strand_jet l (i.val+1)) (n i).val

theorem stack_identity {A : ℕ} (l : ℝ) (n : Occupation A) :
    (stack l n).eval 1 = weight l n := by
  unfold stack weight
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_pow]
  congr 1
  simp [strand, Chebyshev.U_eval_one]
  ring

/-- Polynomial class-angle version of Eq.(6), including every permitted nonempty
occupation vector once. The independent constant fugacity factors are retained. -/
theorem cutoff_face_curvature (l : ℝ) (A : ℕ) :
    3 * (face l A).derivative.eval 1 =
      ∑ n ∈ states A, weight l n * (energy n : ℝ) := by
  unfold face
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simpa only [Jet, stack_identity] using stack_jet l n

theorem cutoff_partition (l : ℝ) (A : ℕ) :
    (face l A).eval 1 = ∑ n ∈ states A, weight l n := by
  simp [face, Polynomial.eval_finsetSum, stack_identity]

theorem normalized_wilson (l : ℝ) (m : ℕ) :
    (face l (3*m+1)).derivative.eval 1 / (face l (3*m+1)).eval 1 =
     (∑ n ∈ states (3*m+1), weight l n * (energy n : ℝ)) /
      (3 * ∑ n ∈ states (3*m+1), weight l n) := by
  rw [← cutoff_face_curvature, ← cutoff_partition]
  by_cases h : (face l (3*m+1)).eval 1 = 0
  · simp [h]
  · field_simp

#print axioms class_character
#print axioms cutoff_face_curvature
#print axioms normalized_wilson
end LQG.Continuum.HanFace

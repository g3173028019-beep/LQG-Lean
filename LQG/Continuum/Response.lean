import LQG.Continuum.HanFace
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact finite response in M. Han, 2612.40411v1, Eqs. 6,8.
The character curvature is pulled back to physical angle; differentiation of a
normalized observable gives its covariance with one-third Casimir.
No estimates in cutoff, vortex fugacity or RG step are used. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace LQG.Continuum.HanFace

def reducedE {A : ℕ} (n : Occupation A) : ℝ := (energy n : ℝ)/3
def weighted (l : ℝ) (A : ℕ) (g : Occupation A → ℝ) : ℝ[X] :=
  ∑ n ∈ states A, C (g n) * stack l n
def moment (l : ℝ) (A : ℕ) (g : Occupation A → ℝ) : ℝ :=
  ∑ n ∈ states A, g n * weight l n
def mean (l : ℝ) (A : ℕ) (g : Occupation A → ℝ) : ℝ :=
  moment l A g / (face l A).eval 1

theorem weighted_identity (l : ℝ) (A : ℕ) (g : Occupation A → ℝ) :
    (weighted l A g).eval 1 = moment l A g := by
  simp [weighted, moment, Polynomial.eval_finsetSum, stack_identity]

theorem weighted_curvature (l : ℝ) (A : ℕ) (g : Occupation A → ℝ) :
    (weighted l A g).derivative.eval 1 = moment l A (fun n => g n * reducedE n) := by
  simp only [weighted, moment, derivative_sum, eval_finsetSum, derivative_mul,
    derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro n _
  have h := stack_jet l n
  simp only [Jet, stack_identity] at h
  unfold reducedE
  linear_combination (g n / 3) * h

theorem face_derivative_moment (l : ℝ) (A : ℕ) :
    (face l A).derivative.eval 1 = moment l A reducedE := by
  simpa [weighted, face] using weighted_curvature l A (fun _ => 1)

theorem positive_weight {l : ℝ} (hl : 0 < l) {A : ℕ} (n : Occupation A) : 0 < weight l n := by
  unfold weight
  apply Finset.prod_pos
  intro i _
  positivity

theorem nonempty_states {A : ℕ} (hA : 3 ≤ A) : (states A).Nonempty := by
  let a : Fin A := ⟨0, by omega⟩
  let oneOcc : Fin (A+1) := ⟨1, by omega⟩
  let n : Occupation A := fun i => if i = a then oneOcc else 0
  have he : energy n = 3 := by
    unfold energy
    rw [Finset.sum_eq_single a]
    · simp [n, oneOcc, a, cas]
    · intro i _ hi; simp [n, hi]
    · simp
  refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simpa [he] using hA

theorem positive_partition {l : ℝ} (hl : 0 < l) {A : ℕ} (hA : 3 ≤ A) :
    0 < (face l A).eval 1 := by
  rw [cutoff_partition]
  exact Finset.sum_pos (fun n _ => positive_weight hl n) (nonempty_states hA)

/-- Image-space derivative at x=1, x=cos(theta/2); for g=reducedE the RHS is
the variance of the actual finite-cutoff Casimir observable. -/
theorem normalized_response {l : ℝ} (hl : 0 < l) {A : ℕ} (hA : 3 ≤ A)
    (g : Occupation A → ℝ) :
    deriv (fun x => (weighted l A g).eval x / (face l A).eval x) 1 =
      mean l A (fun n => g n * reducedE n) - mean l A g * mean l A reducedE := by
  have hn := (positive_partition hl hA).ne'
  change deriv ((fun x => (weighted l A g).eval x) / (fun x => (face l A).eval x)) 1 = _
  rw [((Polynomial.hasDerivAt (weighted l A g) 1).div (Polynomial.hasDerivAt (face l A) 1) hn).deriv]
  rw [weighted_curvature, weighted_identity, face_derivative_moment]
  unfold mean
  field_simp [hn]

private theorem angle_hasDeriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (u/2)) (-Real.sin (t/2)/2) t := by
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
    (Real.hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)

/-- Factor 1/4 is the second derivative in theta (not the Taylor coefficient). -/
theorem angle_second (p : ℝ[X]) :
    deriv (deriv fun t : ℝ => p.eval (Real.cos (t/2))) 0 = -p.derivative.eval 1/4 := by
  have heq : deriv (fun t : ℝ => p.eval (Real.cos (t/2))) =
      fun t : ℝ => p.derivative.eval (Real.cos (t/2)) * (-Real.sin (t/2)/2) := by
    funext t
    simpa only [Function.comp_def] using
      (HasDerivAt.comp_of_eq t (p.hasDerivAt (Real.cos (t/2))) (angle_hasDeriv t) rfl).deriv
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => p.derivative.eval (Real.cos (t/2))) 0 0 := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_of_eq (0:ℝ) (p.derivative.hasDerivAt (Real.cos (0/2))) (angle_hasDeriv 0) rfl
  have h2 : HasDerivAt (fun t : ℝ => -Real.sin (t/2)/2) (-1/4) 0 := by
    have hh := ((HasDerivAt.comp_of_eq (0:ℝ) (Real.hasDerivAt_sin (0/2)) ((hasDerivAt_id' (0:ℝ)).div_const 2) rfl).neg.div_const 2)
    norm_num [Function.comp_def, Pi.neg_def, Pi.div_def, id_def] at hh ⊢
    exact hh
  have hh := (h1.mul h2).deriv
  simp only [Pi.mul_def, zero_div, Real.cos_zero, Real.sin_zero, neg_zero, mul_zero, zero_add] at hh
  rw [hh]
  ring

/-- Direct theta-Hessian characterization of the Wilson inverse coupling including
every finite occupation vector, with positive W(0). -/
theorem angle_wilson {l : ℝ} (hl : 0 < l) {A : ℕ} (hA : 3 ≤ A) :
    -4 * deriv (deriv fun t : ℝ => (face l A).eval (Real.cos (t/2))) 0 /
      (face l A).eval 1 = mean l A reducedE ∧ 0 < (face l A).eval 1 := by
  constructor
  · rw [angle_second, face_derivative_moment]
    unfold mean
    ring
  · exact positive_partition hl hA

#print axioms normalized_response
#print axioms angle_wilson
end LQG.Continuum.HanFace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Positive-volume bounce of a reduced quantum packet
Ashtekar–Corichi–Singh, arXiv:0710.3565v4, IV, (38)–(40).
The starting input is their chiral physical-state volume quadratic form,
not the effective Friedmann equation. The form is unnormalized; divide by
the (positive) squared physical norm to obtain the expectation. We prove
the two moments are positive, derive the full clock dependence by integration,
and prove the unique minimum. We do not construct the physical Hilbert space.
-/
namespace LQG.Phenomenology.SolvableLQC

open MeasureTheory

noncomputable section

/-- For a physical chiral profile F the input dF is its complex derivative.
The result also holds for any measurable profile derivative with these moments. -/
def weight (dF : ℝ → ℂ) (x : ℝ) : ℝ := ‖dF x‖ ^ 2

def momentDensity (dF : ℝ → ℂ) (a x : ℝ) : ℝ :=
  weight dF x * Real.exp (a * x)

def moment (dF : ℝ → ℂ) (c a : ℝ) : ℝ := c * ∫ x, momentDensity dF a x

/-- c=4πγℓ_Pl²λ/κ and κ=√(12πG) in the flat massless model. -/
def volumeForm (dF : ℝ → ℂ) (c κ φ : ℝ) : ℝ :=
  (2 * c) * ∫ x, weight dF x * Real.cosh (κ * (x - φ))

/-- Exact analytic requirements on the squared chiral derivative:
nonzero support of positive measure and existence of both exponential moments. -/
structure VolumeDomain (dF : ℝ → ℂ) (κ : ℝ) : Prop where
  support_pos : 0 < volume (Function.support dF)
  int_plus : Integrable (momentDensity dF (-κ))
  int_minus : Integrable (momentDensity dF κ)

theorem support_momentDensity (dF : ℝ → ℂ) (a : ℝ) :
    Function.support (momentDensity dF a) = Function.support dF := by
  ext x
  simp [Function.mem_support, momentDensity, weight, Real.exp_ne_zero]

theorem moment_pos {dF : ℝ → ℂ} {c a : ℝ} (hc : 0 < c)
    (hs : 0 < volume (Function.support dF))
    (hi : Integrable (momentDensity dF a)) : 0 < moment dF c a := by
  apply mul_pos hc
  apply (integral_pos_iff_support_of_nonneg (fun x => ?_) hi).2
  · rwa [support_momentDensity]
  · unfold momentDensity weight
    positivity

theorem volume_moments {dF : ℝ → ℂ} {κ : ℝ}
    (D : VolumeDomain dF κ) (c φ : ℝ) :
    volumeForm dF c κ φ = moment dF c (-κ) * Real.exp (κ*φ) +
      moment dF c κ * Real.exp (-(κ*φ)) := by
  have heq : (fun x => weight dF x * Real.cosh (κ*(x-φ))) =
      (fun x => momentDensity dF (-κ) x * (Real.exp (κ*φ) / 2) +
        momentDensity dF κ x * (Real.exp (-(κ*φ)) / 2)) := by
    funext x
    unfold momentDensity
    rw [Real.cosh_eq, show κ*(x-φ) = κ*x + -(κ*φ) by ring,
      show -(κ*x + -(κ*φ)) = -κ*x + κ*φ by ring, Real.exp_add, Real.exp_add]
    ring
  unfold volumeForm moment
  rw [heq, integral_add (D.int_plus.mul_const _) (D.int_minus.mul_const _),
    integral_mul_const, integral_mul_const]
  ring

/-- Positive ratio and geometric-mean radius parameterize the bounce without
choosing a sign of the scalar momentum. -/
def bounceTime (κ A B : ℝ) : ℝ := Real.log (Real.sqrt (B / A)) / κ

theorem standard_bounce_time {κ A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    bounceTime κ A B = Real.log (B / A) / (2 * κ) := by
  rw [bounceTime, Real.log_sqrt (div_nonneg hB.le hA.le)]
  ring

theorem quadratic_balance {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A * Real.sqrt (B / A) = Real.sqrt (A * B) := by
  have hr := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have hp := Real.sq_sqrt (mul_nonneg hA.le hB.le)
  have he : (A * Real.sqrt (B/A))^2 = (Real.sqrt (A*B))^2 := by
    rw [mul_pow, hr, hp]
    field_simp
  nlinarith [mul_nonneg hA.le (Real.sqrt_nonneg (B/A)), Real.sqrt_nonneg (A*B)]

theorem centered_moments {κ A B : ℝ} (hκ : 0 < κ) (hA : 0 < A)
    (hB : 0 < B) (φ : ℝ) :
    A * Real.exp (κ*φ) + B * Real.exp (-(κ*φ)) =
      2 * Real.sqrt (A*B) * Real.cosh (κ * (φ - bounceTime κ A B)) := by
  let r := Real.sqrt (B/A)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hB hA)
  have hr2 : r^2 = B/A := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have hAr : A * r = Real.sqrt (A*B) := quadratic_balance hA hB
  have hBr : B * r⁻¹ = A*r := by
    field_simp [hr.ne']
    field_simp [hA.ne'] at hr2
    nlinarith
  have hz : κ * bounceTime κ A B = Real.log r := by
    dsimp [bounceTime, r]
    field_simp [hκ.ne']
  let y := κ * (φ - bounceTime κ A B)
  have hy : κ*φ = y + Real.log r := by dsimp [y]; linarith [hz]
  change _ = 2 * Real.sqrt (A*B) * Real.cosh y
  rw [hy, neg_add, Real.exp_add, Real.exp_add, Real.exp_log hr,
    Real.exp_neg (Real.log r), Real.exp_log hr, Real.cosh_eq, ← hAr]
  calc
    _ = (A*r) * Real.exp y + (B*r⁻¹) * Real.exp (-y) := by ring
    _ = _ := by rw [hBr]; ring

/-- The integrated physical quadratic form has its strictly positive unique
global minimum at the clock reading fixed by the measured moment ratio. -/
theorem unique_volume_minimum {dF : ℝ → ℂ} {c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) (D : VolumeDomain dF κ) :
    let A := moment dF c (-κ)
    let B := moment dF c κ
    let t := bounceTime κ A B
    volumeForm dF c κ t = 2 * Real.sqrt (A*B) ∧
    0 < volumeForm dF c κ t ∧
    ∀ φ ≠ t, volumeForm dF c κ t < volumeForm dF c κ φ := by
  dsimp only
  let A := moment dF c (-κ)
  let B := moment dF c κ
  let t := bounceTime κ A B
  have hA : 0 < A := moment_pos hc D.support_pos D.int_plus
  have hB : 0 < B := moment_pos hc D.support_pos D.int_minus
  have hcen (φ : ℝ) : volumeForm dF c κ φ =
      2 * Real.sqrt (A*B) * Real.cosh (κ*(φ-t)) :=
    (volume_moments D c φ).trans (centered_moments hκ hA hB φ)
  have hmin : volumeForm dF c κ t = 2 * Real.sqrt (A*B) := by simp [hcen]
  have hmpos : 0 < 2 * Real.sqrt (A*B) := by positivity
  refine ⟨hmin, hmin.symm ▸ hmpos, ?_⟩
  intro φ hφ
  rw [← show t = bounceTime κ A B from rfl, hmin, hcen]
  simpa using mul_lt_mul_of_pos_left (Real.one_lt_cosh.2 (mul_ne_zero hκ.ne' (sub_ne_zero.mpr hφ))) hmpos

end
end LQG.Phenomenology.SolvableLQC

#print axioms LQG.Phenomenology.SolvableLQC.unique_volume_minimum

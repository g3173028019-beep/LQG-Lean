import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Branch-independent coherent spinor overlap of the Lorentzian EPRL propagator.
Barrett et al., arXiv:0907.2440v4, §4.2.1, eqs. (18)–(19). -/
namespace LQG.SpinFoam

open Complex
open scoped ComplexConjugate
abbrev Spinor := ℂ × ℂ

def herm (u v : Spinor) : ℂ := conj u.1 * v.1 + conj u.2 * v.2
def areaDet (u v : Spinor) : ℂ := u.1 * v.2 - u.2 * v.1
def sizeSq (u : Spinor) : ℝ := normSq u.1 + normSq u.2
def antipode (u : Spinor) : Spinor := (-conj u.2, conj u.1)
def scale (t : ℂ) (u : Spinor) : Spinor := (t * u.1, t * u.2)

theorem sizeSq_antipode (u : Spinor) : sizeSq (antipode u) = sizeSq u := by
  simp [sizeSq, antipode, add_comm]

theorem lagrange (u v : Spinor) :
    normSq (herm u v) + normSq (areaDet u v) = sizeSq u * sizeSq v := by
  simp only [herm, areaDet, sizeSq, normSq_apply, add_re, add_im, sub_re, sub_im,
    mul_re, mul_im, conj_re, conj_im]
  ring

theorem sizeSq_pos {u : Spinor} (hu : u ≠ (0, 0)) : 0 < sizeSq u := by
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
    simpa [sizeSq, h] using normSq_pos.mpr h'
  · exact add_pos_of_pos_of_nonneg (normSq_pos.mpr h) (normSq_nonneg _)

theorem det_zero_iff (u v : Spinor) (hu : u ≠ (0, 0)) :
    areaDet u v = 0 ↔ ∃ t : ℂ, v = scale t u := by
  constructor
  · intro h
    have he : u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp h
    by_cases h₁ : u.1 = 0
    · have h₂ : u.2 ≠ 0 := fun hz => hu (Prod.ext h₁ hz)
      have hz : v.1 = 0 := (mul_eq_zero.mp (by simpa [h₁] using he.symm)).resolve_left h₂
      refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
      · simp [scale, h₁, hz]
      · simp [scale, h₂]
    · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
      · simp [scale, h₁]
      · change v.2 = (v.1 / u.1) * u.2
        field_simp
        simpa only [mul_comm] using he
  · rintro ⟨t, rfl⟩
    unfold areaDet scale
    ring

/-- A coherent spin projection evaluated on a nonzero transported spinor.
The boundary spinor is unit-normalized in the theorems below. -/
noncomputable def projection (z xi : Spinor) : ℝ := normSq (herm z xi) / sizeSq z

theorem projection_nonneg (z xi : Spinor) : 0 ≤ projection z xi := by
  exact div_nonneg (normSq_nonneg _) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem projection_le_one {z xi : Spinor} (hz : z ≠ (0, 0)) (hxi : sizeSq xi = 1) :
    projection z xi ≤ 1 := by
  apply (div_le_one (sizeSq_pos hz)).mpr
  have h := lagrange z xi
  rw [hxi, mul_one] at h
  linarith [normSq_nonneg (areaDet z xi)]

theorem projection_eq_one {z xi : Spinor} (hz : z ≠ (0, 0)) (hxi : sizeSq xi = 1) :
    projection z xi = 1 ↔ ∃ t : ℂ, xi = scale t z := by
  rw [← det_zero_iff z xi hz]
  have h := lagrange z xi
  rw [hxi, mul_one] at h
  change normSq (herm z xi) / sizeSq z = 1 ↔ _
  rw [div_eq_one_iff_eq (sizeSq_pos hz).ne']
  constructor
  · intro e
    exact normSq_eq_zero.mp (by linarith)
  · intro e
    rw [e, normSq_zero, add_zero] at h
    exact h

/-- Eq. (18): the positive ratio whose logarithm is weighted by j_ab in Re(S). -/
noncomputable def wedgeRatio (za zb xiab xiba : Spinor) : ℝ :=
  projection za xiab * projection zb (antipode xiba)

theorem wedgeRatio_le_one {a b x y : Spinor} (ha : a ≠ (0,0)) (hb : b ≠ (0,0))
    (hx : sizeSq x = 1) (hy : sizeSq y = 1) : wedgeRatio a b x y ≤ 1 := by
  exact mul_le_one₀ (projection_le_one ha hx) (projection_nonneg ..)
    (projection_le_one hb ((sizeSq_antipode y).trans hy))

theorem wedgeRatio_eq_one {a b x y : Spinor} (ha : a ≠ (0,0)) (hb : b ≠ (0,0))
    (hx : sizeSq x = 1) (hy : sizeSq y = 1) :
    wedgeRatio a b x y = 1 ↔ (∃ c, x = scale c a) ∧ (∃ d, antipode y = scale d b) := by
  let hya := (sizeSq_antipode y).trans hy
  rw [← projection_eq_one ha hx, ← projection_eq_one hb hya]
  constructor
  · intro he
    have h₁ := projection_le_one ha hx
    have h₂ := projection_le_one hb hya
    have h₃ := mul_le_mul_of_nonneg_left h₂ (projection_nonneg a x)
    have h₄ := mul_le_mul_of_nonneg_right h₁ (projection_nonneg b (antipode y))
    change projection a x * projection b (antipode y) = 1 at he
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    simp [wedgeRatio,h₁,h₂]

#print axioms lagrange
#print axioms det_zero_iff
#print axioms wedgeRatio_le_one
#print axioms wedgeRatio_eq_one
end LQG.SpinFoam

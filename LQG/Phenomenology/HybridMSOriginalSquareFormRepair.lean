import LQG.Phenomenology.HybridFockOccupationRepair
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Original normalized massive MS single-mode signed counterterm form on
the true number and minimal mass-number coefficient graphs. The A² term
is always a mass graph norm, never an assumed Hilbert A² action. The
complete square and both signed residual number terms are recovered as
absolutely convergent infinite sums, for unrestricted occupation. -/
namespace LQG.Phenomenology.HybridMSOriginalSquareFormRepair
open HybridFockOccupationRepair
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Actual Hilbert oscillator cross terms have absolutely convergent sum
on the two square-summable rows. -/
theorem inner_series_summable (u v : ℕ → H)
    (hu : Summable (fun n => ‖u n‖^2)) (hv : Summable (fun n => ‖v n‖^2)) :
    Summable (fun n => ⟪u n,v n⟫_ℝ) := by
  have hdom : Summable (fun n => (‖u n‖^2+‖v n‖^2)/2) := (hu.add hv).div_const 2
  refine hdom.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs]
  have h := abs_real_inner_le_norm (u n) (v n)
  nlinarith [sq_nonneg (‖u n‖-‖v n‖)]

/-- The original oscillator-row squared norm expansion on the whole
number-form graph, using actual convergent real Hilbert sums. -/
theorem square_row_tsum (u v : ℕ → H) (a : ℝ)
    (hu : Summable (fun n => ‖u n‖^2)) (hv : Summable (fun n => ‖v n‖^2)) :
    Summable (fun n => ‖u n+a • v n‖^2) ∧
      (∑' n, ‖u n+a • v n‖^2) =
        (∑' n, ‖u n‖^2)+2*a*(∑' n, ⟪u n,v n⟫_ℝ)+a^2*(∑' n, ‖v n‖^2) := by
  have hs1 := (inner_series_summable u v hu hv).mul_left (2*a)
  have hs2 := hv.mul_left (a^2)
  have hs := (hu.add hs1).add hs2
  have he : ∀ n : ℕ, ‖u n+a • v n‖^2 =
      ‖u n‖^2+2*a*⟪u n,v n⟫_ℝ+a^2*‖v n‖^2 := by
    intro n
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨hs.congr (fun n => (he n).symm), ?_⟩
  calc
    (∑' n, ‖u n+a • v n‖^2) =
        ∑' n, (‖u n‖^2+2*a*⟪u n,v n⟫_ℝ+a^2*‖v n‖^2) := tsum_congr he
    _ = _ := by rw [(hu.add hs1).tsum_add hs2, hu.tsum_add hs1,tsum_mul_left,tsum_mul_left]

/-- Mixed original number form, with actual n weighting. This is not
assumed to have a Hilbert-valued product operator on the same vector. -/
theorem mixed_number_summable (f a : ℕ → H)
    (hf : Summable (fun n : ℕ => (n : ℝ)*‖f n‖^2))
    (ha : Summable (fun n : ℕ => (n : ℝ)*‖a n‖^2)) :
    Summable (fun n : ℕ => (n : ℝ)*⟪f n,a n⟫_ℝ) := by
  have hu : Summable (fun n : ℕ => ‖Real.sqrt (n:ℝ) • f n‖^2) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)] using hf
  have hv : Summable (fun n : ℕ => ‖Real.sqrt (n:ℝ) • a n‖^2) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)] using ha
  have h := inner_series_summable (fun n : ℕ => Real.sqrt (n:ℝ) • f n)
    (fun n : ℕ => Real.sqrt (n:ℝ) • a n) hu hv
  refine h.congr ?_
  intro n
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The exact original normalized scalar oscillator renormalized signed
form identity. The two inputs are the physical coefficients f and the
true minimal mass output coefficients a=A f. Creation/annihilation
are the actual all-occupation rows. Original normal ordering coefficient
+1/ω³ multiplies the squared mass output; the counterpart −A²N/ω³ in the
square representation is a number-weighted mass output norm. -/
theorem original_renormalized_square_form (ω : ℝ) (f a : ℕ → H)
    (hω : 0 < ω)
    (hf0 : Summable (fun n => ‖f n‖^2))
    (ha0 : Summable (fun n => ‖a n‖^2))
    (hfN : Summable (fun n : ℕ => (n:ℝ)*‖f n‖^2))
    (haN : Summable (fun n : ℕ => (n:ℝ)*‖a n‖^2)) :
    Summable (fun n => ‖annihilate f n+(1/ω^2) • create a n‖^2) ∧
    Summable (fun n : ℕ => (n:ℝ)*⟪f n,a n⟫_ℝ) ∧
    Summable (fun n => ⟪annihilate f n,create a n⟫_ℝ) ∧
    ω*(∑' n : ℕ, (n:ℝ)*‖f n‖^2) +
      (2/ω)*(∑' n, ⟪annihilate f n,create a n⟫_ℝ) +
      (2/ω)*(∑' n : ℕ, (n:ℝ)*⟪f n,a n⟫_ℝ) +
      (1/ω^3)*(∑' n, ‖a n‖^2) =
    ω*(∑' n, ‖annihilate f n+(1/ω^2) • create a n‖^2) +
      (2/ω)*(∑' n : ℕ, (n:ℝ)*⟪f n,a n⟫_ℝ) -
      (1/ω^3)*(∑' n : ℕ, (n:ℝ)*‖a n‖^2) := by
  obtain ⟨hb,hbN⟩ := annihilate_number_graph f hfN
  obtain ⟨hc,hcN⟩ := create_number_graph a ha0 haN
  obtain ⟨hL,hLsq⟩ := square_row_tsum (annihilate f) (create a) (1/ω^2) hb hc
  refine ⟨hL,mixed_number_summable f a hfN haN,inner_series_summable _ _ hb hc, ?_⟩
  rw [hLsq,hbN,hcN]
  field_simp [hω.ne']
  <;> ring

#print axioms inner_series_summable
#print axioms square_row_tsum
#print axioms mixed_number_summable
#print axioms original_renormalized_square_form
end LQG.Phenomenology.HybridMSOriginalSquareFormRepair

import LQG.SpinFoam.MelonReducedAbel
import LQG.SpinFoam.MelonPositiveAbel

/-! The actual diagonal two-vertex contraction (matching boundary state
and crossing convention) is a positive spin-family. Its exact uncut
quartic-resolvent integral as q↑1 tends in the extended nonnegative
reals to the undamped physical spin sum. Thus cancellation between
different labels cannot conceal its divergence. This makes no claim
about the finiteness of the undamped limit itself. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
def diagonalWeight (γ : ℝ) (b : External→ℕ) (A : Boundary) (c : ℕ) (n : Spins) : ℝ :=
  (faceWeight n * sewWeight n b) * ∫u, normSq (finiteVertex γ (boundary n b A u) c) ∂U

lemma diagonal_nonnegative (γ : ℝ) (b : External→ℕ) (A : Boundary) (c : ℕ) (n : Spins) :
    0 ≤ diagonalWeight γ b A c n := by
  unfold diagonalWeight faceWeight sewWeight
  exact mul_nonneg
    (mul_nonneg (prod_nonneg fun _ _ => (dim_pos _).le) (prod_nonneg fun _ _ => (dim_pos _).le))
    (integral_nonneg fun _ => normSq_nonneg _)

lemma diagonal_term (γ : ℝ) (b : External→ℕ) (A : Boundary) (c : ℕ) (n : Spins) :
    pairTerm γ b A A c c n = (diagonalWeight γ b A c n : ℂ) := by
  unfold pairTerm diagonalWeight
  rw [ofReal_mul,←integral_complex_ofReal]
  simp_rw [normSq_eq_conj_mul_self]

def totalSpin (n : Spins) : ℕ := ∑ i, n i

lemma damping_total (q : ℝ) (n : Spins) : damp q n = (q:ℂ)^totalSpin n := by
  simp only [damp,totalSpin,prod_pow_eq_pow_sum]

def diagonalRegulated (q γ : ℝ) (b : External→ℕ) (A : Boundary) (c : ℕ) : ℝ :=
  (∫x, integrated3 q γ b A A c c x ∂V).re

lemma diagonal_exact (q γ : ℝ) (q0 : 0≤q) (q1 : q<1) (b : External→ℕ)
    (A : Boundary) (c : ℕ) :
    HasSum (fun n : Spins => diagonalWeight γ b A c n * q^totalSpin n)
      (diagonalRegulated q γ b A c) := by
  have H := Complex.hasSum_re (reduced_abel q γ q0 q1 b A A c c)
  simp only [diagonal_term,damping_total,←ofReal_pow,←ofReal_mul,ofReal_re,
    diagonalRegulated] at H
  convert H using 1
  ext n;ring

lemma positive_abel_eq (q γ : ℝ) (q0 : 0≤q) (q1 : q<1) (b : External→ℕ)
    (A : Boundary) (c : ℕ) :
    ENNReal.ofReal (diagonalRegulated q γ b A c) =
      BulkCounting.positiveAbel (diagonalWeight γ b A c) totalSpin q := by
  rw [←(diagonal_exact q γ q0 q1 b A c).tsum_eq,BulkCounting.positiveAbel]
  exact ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (diagonal_nonnegative γ b A c n) (pow_nonneg q0 _))
    (diagonal_exact q γ q0 q1 b A c).summable

theorem diagonal_undamped_limit (γ : ℝ) (b : External→ℕ) (A : Boundary) (c : ℕ) :
    Tendsto (fun q : ℝ => ENNReal.ofReal (diagonalRegulated q γ b A c))
      (𝓝[Set.Ico 0 1] 1) (𝓝 (∑' n, ENNReal.ofReal (diagonalWeight γ b A c n))) := by
  apply (BulkCounting.positive_abel_limit (diagonalWeight γ b A c) totalSpin
    (diagonal_nonnegative γ b A c)).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (positive_abel_eq q γ hq.1 hq.2 b A c).symm

#print axioms diagonal_nonnegative
#print axioms diagonal_undamped_limit
end
end LQG.SpinFoam.Melon

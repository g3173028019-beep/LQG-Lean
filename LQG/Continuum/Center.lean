import LQG.Continuum.HanFace
/-! M. Han, arXiv:2612.40411v1, Sec. IV and Fig. 2.
Center response as a parity observable of the actual finite Casimir ensemble. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace LQG.Continuum.HanFace

/-- k(k+2) and k have identical parity, not just at the condensation spin. -/
theorem center_cas_parity (k : ℕ) : (-1:ℝ)^(cas k) = (-1:ℝ)^k := by
  rw [neg_one_pow_eq_pow_mod_two (cas k), neg_one_pow_eq_pow_mod_two k]
  congr 1
  unfold cas
  rw [Nat.mul_mod, Nat.add_mod]
  have h := Nat.mod_lt k (by decide : 2 > 0)
  interval_cases k % 2 <;> norm_num

theorem strand_center (l : ℝ) (k : ℕ) :
    (strand l k).eval (-1) = (-1:ℝ)^(cas k) * (strand l k).eval 1 := by
  simp only [strand, eval_mul, eval_C, Chebyshev.U_eval_neg_one, Chebyshev.U_eval_one,
    Int.cast_natCast, Int.cast_negOnePow_natCast, center_cas_parity]
  ring

theorem stack_center {A : ℕ} (l : ℝ) (n : Occupation A) :
    (stack l n).eval (-1) = (-1:ℝ)^(energy n) * weight l n := by
  rw [← stack_identity]
  simp only [stack, eval_prod, eval_pow, strand_center, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp only [← pow_mul, energy]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

/-- At all finite cutoffs F(-1) is the even weight minus the odd weight. -/
theorem center_balance (l : ℝ) (A : ℕ) :
    (face l A).eval (-1) =
      (∑ n ∈ (states A).filter (fun n => Even (energy n)), weight l n) -
      (∑ n ∈ (states A).filter (fun n => ¬ Even (energy n)), weight l n) := by
  classical
  simp only [face, eval_finsetSum, stack_center, neg_one_pow_eq_ite]
  rw [← Finset.sum_filter_add_sum_filter_not (states A) (fun n => Even (energy n))
    (fun n => (if Even (energy n) then (1:ℝ) else -1) * weight l n)]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_filter.mp hn).2]
  · apply Finset.sum_congr rfl
    intro n hn
    simp [(Finset.mem_filter.mp hn).2]

theorem balanced_iff (l : ℝ) (A : ℕ) : (face l A).eval (-1) = 0 ↔
    (∑ n ∈ (states A).filter (fun n => Even (energy n)), weight l n) =
    (∑ n ∈ (states A).filter (fun n => ¬ Even (energy n)), weight l n) := by
  rw [center_balance, sub_eq_zero]
#print axioms stack_center
#print axioms balanced_iff
end LQG.Continuum.HanFace

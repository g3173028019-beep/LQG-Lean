import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Actual torus cubic-count ultraviolet convergence used in the normalized
massive MS full common form. The hypothesis is the explicit cubic bound on
the frequency-ordered mode enumeration, including multiplicity. No
summability of the target mode series is assumed. -/
namespace LQG.Phenomenology.HybridMSModeSeriesRepair
open scoped BigOperators
open Filter

/-- The original cubic lattice counting is sufficient for every inverse
power strictly above three. The positive shift n+1 incorporates every mode
including the first. -/
theorem cubic_mode_count_summable (ω : ℕ → ℝ) (C p : ℝ)
    (hω : ∀ n, 0 < ω n) (hC : 0 < C) (hp : 3 < p)
    (hcount : ∀ n : ℕ, (n : ℝ)+1 ≤ C * ω n ^ (3 : ℕ)) :
    Summable (fun n => ω n ^ (-p)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-p/3)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun n : ℕ => ((n : ℝ)+1) ^ (-p/3)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hbase
  refine (hshift.mul_left ((C ^ (-p/3))⁻¹)).of_nonneg_of_le (fun n => Real.rpow_nonneg (hω n).le _) ?_
  intro n
  have hn : 0 < (n : ℝ)+1 := by positivity
  have h := Real.rpow_le_rpow_of_nonpos hn (hcount n) (show -p/3 ≤ 0 by linarith)
  rw [Real.mul_rpow hC.le (pow_nonneg (hω n).le _), ← Real.rpow_natCast,
    ← Real.rpow_mul (hω n).le, show ((3 : ℕ) : ℝ) * (-p/3) = -p by norm_num <;> ring] at h
  have hcpos := Real.rpow_pos_of_pos hC (-p/3)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hcpos).2
  simpa only [mul_comm] using h

/-- Every bare update, new pair-annihilator residual, additional old-row
leakage majorant and number/mass-number summability exponent in the source
proof satisfies the strict cubic-count threshold. -/
theorem actual_common_form_power_series (ω : ℕ → ℝ) (C δ η : ℝ)
    (hω : ∀ n, 0 < ω n) (hC : 0 < C)
    (hcount : ∀ n : ℕ, (n : ℝ)+1 ≤ C * ω n ^ (3 : ℕ))
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hη : 0 < η) :
    Summable (fun n => ω n ^ (-4+2*δ)) ∧
    Summable (fun n => ω n ^ (-3-2*η)) ∧
    Summable (fun n => ω n ^ (-7+2*δ)) ∧
    Summable (fun n => ω n ^ (-4+4*δ)) ∧
    Summable (fun n => ω n ^ (-5+2*δ)) := by
  have H : ∀ q : ℝ, q < -3 → Summable (fun n => ω n ^ q) := by
    intro q hq
    simpa only [neg_neg] using cubic_mode_count_summable ω C (-q) hω hC (by linarith) hcount
  exact ⟨H _ (by linarith), H _ (by linarith), H _ (by linarith),
    H _ (by linarith), H _ (by linarith)⟩

/-- The earlier-mode leakage is triangular, not a sum of independent
one-mode errors. This bound directly controls that exact triangular series
using a sufficiently small summability slack, for every δ<1/4. -/
theorem triangular_mode_leakage_summable (ω : ℕ → ℝ) (C δ : ℝ)
    (hω : ∀ n, 1 ≤ ω n) (hmono : Monotone ω) (hC : 0 < C)
    (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hcount : ∀ n : ℕ, (n : ℝ)+1 ≤ C * ω n ^ (3 : ℕ)) :
    Summable (fun k => ω k ^ (-4+2*δ) *
       (1 + ∑ i ∈ Finset.range k, ω i ^ (-3+2*δ))) := by
  let ε := (1-4*δ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hex : 0 ≤ 2*δ+ε := by linarith
  have hωp : ∀ n, 0 < ω n := fun n => zero_lt_one.trans_le (hω n)
  have H : ∀ q : ℝ, q < -3 → Summable (fun n => ω n ^ q) := by
    intro q hq
    simpa only [neg_neg] using cubic_mode_count_summable ω C (-q) hωp hC (by linarith) hcount
  have hS := H (-3-ε) (by linarith)
  let S := ∑' i, ω i ^ (-3-ε)
  have hSn : 0 ≤ S := tsum_nonneg (fun i => Real.rpow_nonneg (hωp i).le _)
  have hsum : ∀ k, (∑ i ∈ Finset.range k, ω i ^ (-3+2*δ)) ≤
      ω k ^ (2*δ+ε) * S := by
    intro k
    calc
      (∑ i ∈ Finset.range k, ω i ^ (-3+2*δ)) ≤
        ∑ i ∈ Finset.range k, ω k ^ (2*δ+ε) * ω i ^ (-3-ε) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [show -3+2*δ = (2*δ+ε)+(-3-ε) by ring, Real.rpow_add (hωp i)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hωp i).le (hmono (Finset.mem_range.mp hi).le) hex)
            (Real.rpow_nonneg (hωp i).le _)
      _ = ω k ^ (2*δ+ε) * ∑ i ∈ Finset.range k, ω i ^ (-3-ε) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ ω k ^ (2*δ+ε) * S :=
        mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (hωp i).le _))
          (Real.rpow_nonneg (hωp k).le _)
  have htail := H (-4+4*δ+ε) (by dsimp [ε]; linarith)
  have hdom := htail.mul_left (1+S)
  refine hdom.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg (hωp k).le _)
    (add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hωp i).le _)))) ?_
  intro k
  have hone : 1 ≤ ω k ^ (2*δ+ε) := Real.one_le_rpow (hω k) hex
  calc
    ω k ^ (-4+2*δ) * (1 + ∑ i ∈ Finset.range k, ω i ^ (-3+2*δ)) ≤
        ω k ^ (-4+2*δ) * (ω k ^ (2*δ+ε) * (1+S)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hωp k).le _)
          linarith [hsum k, hone]
    _ = (1+S) * ω k ^ (-4+4*δ+ε) := by
      have heq : ω k ^ (-4+4*δ+ε) = ω k ^ (-4+2*δ) * ω k ^ (2*δ+ε) := by
        calc
          ω k ^ (-4+4*δ+ε) = ω k ^ ((-4+2*δ)+(2*δ+ε)) := by congr 1 <;> ring
          _ = _ := Real.rpow_add (hωp k) _ _
      rw [heq]
      ring

#print axioms cubic_mode_count_summable
#print axioms actual_common_form_power_series
#print axioms triangular_mode_leakage_summable
end LQG.Phenomenology.HybridMSModeSeriesRepair

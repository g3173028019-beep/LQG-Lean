import LQG.Phenomenology.HybridFockOccupationRepair
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Actual paired Gowdy Fock number representation, normalized by
(H₀+1)^(-1/2). Occupations are multisets of signed positive integer
frequencies. The actual H₀ energy and all number-mode weights are defined
on this occupation space; their global bound is proved by nonnegative
double summation. No finite-particle energy estimate is an input. -/
namespace LQG.Phenomenology.GowdyOriginalFockRepair
open scoped BigOperators ENNReal
open Set
set_option maxHeartbeats 500000
abbrev Mode := ℕ × Bool
abbrev Occ := Multiset Mode
abbrev Fock := lp (fun _ : Occ => ℂ) 2
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def freq (m : Mode) : ℝ := (m.1 : ℝ)+1
lemma freq_one_le (m : Mode) : 1 ≤ freq m := by unfold freq; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma freq_pos (m : Mode) : 0 < freq m := zero_lt_one.trans_le (freq_one_le m)

/-- The actual free field energy eigenvalue: each occupied signed mode
contributes its positive integer frequency. -/
noncomputable def energy (q : Occ) : ℝ :=
  ∑ m ∈ q.toFinset, freq m * (q.count m : ℝ)
lemma energy_nonneg (q : Occ) : 0 ≤ energy q :=
  Finset.sum_nonneg (fun m _ => mul_nonneg (freq_pos m).le (by positivity))

/-- Exact source diagonal normalization of arbitrary Fock vectors. -/
noncomputable def normalized (f : Fock) (q : Occ) : ℂ :=
  (1/Real.sqrt (1+energy q)) • f q

theorem normalized_norm_sq (f : Fock) (q : Occ) :
    ‖normalized f q‖^2 = ‖f q‖^2/(1+energy q) := by
  have hp : 0 < 1+energy q := by linarith [energy_nonneg q]
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    div_pow, one_pow, Real.sq_sqrt hp.le]
  ring

theorem fock_norm_sq (f : Fock) : (∑' q : Occ, ‖f q‖^2) = ‖f‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) f).symm
theorem fock_square_summable (f : Fock) : Summable (fun q : Occ => ‖f q‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

/-- The actual normalized wavefunction is square summable and its norm is
at most the original Fock norm. -/
theorem normalized_square_bound (f : Fock) :
    Summable (fun q : Occ => ‖normalized f q‖^2) ∧
      (∑' q : Occ, ‖normalized f q‖^2) ≤ ‖f‖^2 := by
  have h : ∀ q, ‖normalized f q‖^2 ≤ ‖f q‖^2 := by
    intro q
    rw [normalized_norm_sq]
    apply (div_le_iff₀ (by linarith [energy_nonneg q] : 0 < 1+energy q)).2
    nlinarith [mul_nonneg (sq_nonneg ‖f q‖) (energy_nonneg q)]
  have hs := (fock_square_summable f).of_nonneg_of_le (fun q => sq_nonneg _) h
  exact ⟨hs, (hs.tsum_le_tsum h (fock_square_summable f)).trans_eq (fock_norm_sq f)⟩

noncomputable def numberTerm (f : Fock) (m : Mode) (q : Occ) : ℝ :=
  (q.count m : ℝ)*‖normalized f q‖^2
noncomputable def weightedNumber (f : Fock) (m : Mode) (q : Occ) : ℝ :=
  (freq m*(q.count m : ℝ))*‖normalized f q‖^2

lemma numberTerm_nonneg (f : Fock) (m : Mode) (q : Occ) :
    0 ≤ numberTerm f m q := by unfold numberTerm; positivity
lemma weightedNumber_nonneg (f : Fock) (m : Mode) (q : Occ) :
    0 ≤ weightedNumber f m q := by
  unfold weightedNumber
  exact mul_nonneg (mul_nonneg (freq_pos m).le (by positivity)) (sq_nonneg _)

lemma weightedNumber_zero_outside (f : Fock) (q : Occ) (m : Mode)
    (hm : m ∉ q.toFinset) : weightedNumber f m q = 0 := by
  have hq : m ∉ q := fun h => hm (Multiset.mem_toFinset.mpr h)
  simp [weightedNumber, Multiset.count_eq_zero_of_notMem hq]

/-- At each actual occupation the whole physical mode sum is finite because
the mode multiplicities outside its multiset vanish, not because we truncate
the full Fock Hilbert space. -/
theorem occupation_energy_column (f : Fock) (q : Occ) :
    Summable (fun m => weightedNumber f m q) ∧
      (∑' m : Mode, weightedNumber f m q) = energy q * ‖normalized f q‖^2 := by
  refine ⟨summable_of_ne_finset_zero (s := q.toFinset) (weightedNumber_zero_outside f q),
    ?_⟩
  rw [tsum_eq_sum (s := q.toFinset) (weightedNumber_zero_outside f q)]
  simp only [weightedNumber, energy, Finset.sum_mul]


#print axioms normalized_norm_sq
#print axioms occupation_energy_column
end LQG.Phenomenology.GowdyOriginalFockRepair

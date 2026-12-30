import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spin-half punctures on a spherical SU(2) Chern–Simons isolated horizon
Input: level-k truncated spin-half fusion, with doubled intermediate spin
j∈{0,…,k}; source: Engle–Noui–Perez–Pranzetti, arXiv:1103.2723, §III.
The external punctures are individually labeled and all have spin 1/2.
The final intertwiner is the vacuum, i.e. j=0.
No microscopic counting for unrestricted labels or value of γ is assumed.
-/

namespace LQG.Phenomenology.Horizon

/-- Number of fusion channels ending in doubled spin j after n ordered insertions. -/
def channels (k : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | n+1, 0 => channels k n 1
  | n+1, j+1 => if j+1 ≤ k then channels k n j + channels k n (j+2) else 0

/-- Ordinary SU(2), i.e. no level cutoff on intermediate representations. -/
def ordinary : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | n+1, 0 => ordinary n 1
  | n+1, j+1 => ordinary n j + ordinary n (j+2)

theorem beyond_level {k j : ℕ} (hj : k < j) (n : ℕ) : channels k n j = 0 := by
  cases n <;> cases j <;> simp_all [channels]

theorem ordinary_unreachable {n j : ℕ} (h : n < j) : ordinary n j = 0 := by
  induction n generalizing j with
  | zero => simp [ordinary, Nat.ne_of_gt h]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => simp only [ordinary]; rw [ih (by omega), ih (by omega)]

theorem cutoff_monotone (n j : ℕ) {k l : ℕ} (h : k ≤ l) :
    channels k n j ≤ channels l n j := by
  induction n generalizing j with
  | zero => simp [channels]
  | succ n ih =>
    cases j with
    | zero => simpa only [channels] using ih 1
    | succ j =>
      by_cases hj : j+1 ≤ k
      · have hl := le_trans hj h
        simp only [channels, ite_eq_left hj, ite_eq_left hl]
        exact Nat.add_le_add (ih j) (ih (j+2))
      · simp only [channels, ite_eq_right hj, Nat.zero_le]

theorem below_ordinary (k n j : ℕ) : channels k n j ≤ ordinary n j := by
  induction n generalizing j with
  | zero => simp [channels, ordinary]
  | succ n ih =>
    cases j with
    | zero => exact ih 1
    | succ j =>
      by_cases hj : j+1 ≤ k
      · simpa only [channels, ordinary, ite_eq_left hj] using Nat.add_le_add (ih j) (ih (j+2))
      · simp [channels, ordinary, hj]

theorem odd_parity_no_channels (k n j : ℕ) (h : (n+j)%2=1) :
    channels k n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [channels]
  | succ n ih =>
    cases j with
    | zero => exact ih 1 (by omega)
    | succ j =>
      by_cases hj : j+1 ≤ k
      · simp only [channels, ite_eq_left hj]
        rw [ih j (by omega), ih (j+2) (by omega)]
      · simp [channels, hj]

/-- The triangle inequality is sharpened using both endpoints: a walk from 0
to j cannot touch the forbidden level k+1 if n+j<2(k+1). -/
theorem cutoff_invisible {k n j : ℕ} (h : n+j < 2*(k+1)) :
    channels k n j = ordinary n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => exact ih (j := 1) (by omega)
    | succ j =>
      by_cases hj : j+1 ≤ k
      · simp only [channels, ordinary, ite_eq_left hj]
        rw [ih (j := j) (by omega), ih (j := j+2) (by omega)]
      · rw [beyond_level (by omega), ordinary_unreachable (by omega)]

theorem max_spin_channel (n : ℕ) : ordinary n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ordinary, ih, ordinary_unreachable (by omega : n < n+2), Nat.add_zero]

/-- Exactly one channel is lost at the first reachable cutoff. This is
a statement for all levels and endpoints, not numerical evaluation. -/
theorem first_missing_channel {k n j : ℕ} (h : n+j=2*(k+1)) (hj : j ≤ k+1) :
    ordinary n j = channels k n j + 1 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases htop : j = k+1
    · have hn : n+1=j := by omega
      rw [hn, max_spin_channel, beyond_level (by omega)]
    · cases j with
      | zero => exact ih (j := 1) (by omega) (by omega)
      | succ j =>
        have hcut : j+1 ≤ k := by omega
        have hh := ih (j := j+2) (by omega) (by omega)
        have hl := cutoff_invisible (k := k) (n := n) (j := j) (by omega)
        simp only [channels, ordinary, ite_eq_left hcut]
        omega

/-- Spherical conformal-block dimensions at and just before first clipping. -/
theorem vacuum_cutoff_threshold (k n : ℕ) (h : n ≤ k) :
    channels k (2*n) 0 = ordinary (2*n) 0 ∧
    ordinary (2*(k+1)) 0 = channels k (2*(k+1)) 0 + 1 :=
  ⟨cutoff_invisible (by omega), first_missing_channel (by omega) (by omega)⟩

theorem k_one_vacuum (n : ℕ) : channels 1 (2*n) 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp only [channels, Nat.le_refl, ite_true]
    rw [beyond_level (by decide : (1:ℕ)<2), Nat.add_zero, ih]

private theorem k_two_balance (m : ℕ) : channels 2 (m+1) 2 = channels 2 (m+1) 0 := by
  change (if 2 ≤ 2 then channels 2 m 1 + channels 2 m 3 else 0) = channels 2 m 1
  simp [beyond_level (by decide : (2:ℕ)<3)]

/-- At k=2, a nonempty set of 2n spin-half punctures has degeneracy 2^(n−1). -/
theorem k_two_vacuum (n : ℕ) : channels 2 (2*n+2) 0 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : channels 2 (2*n+2) 2 = channels 2 (2*n+2) 0 := k_two_balance (2*n+1)
    rw [show 2*(n+1)+2=(2*n+2)+2 by omega]
    change channels 2 (2*n+2) 0 + channels 2 (2*n+2) 2 = _
    rw [hs, ih, pow_succ]
    omega

/-- The entropy is an exactly evaluated *single fixed-label sector*, not the
full microcanonical entropy. Empty (odd-parity) sectors have no entropy here. -/
theorem entropy_k_two (n : ℕ) :
    Real.log (channels 2 (2*n+2) 0 : ℝ) = (n : ℝ) * Real.log 2 := by
  rw [k_two_vacuum]
  push_cast
  exact Real.log_pow 2 n

end LQG.Phenomenology.Horizon

#print axioms LQG.Phenomenology.Horizon.vacuum_cutoff_threshold
#print axioms LQG.Phenomenology.Horizon.entropy_k_two

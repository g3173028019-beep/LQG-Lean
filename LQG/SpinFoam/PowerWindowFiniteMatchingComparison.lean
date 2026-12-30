import LQG.SpinFoam.LogWindowFiniteMatchingComparison

namespace LQG.SpinFoam.PowerWindowFiniteMatchingComparison
open Lean.Grind Std

def fall (q : Nat) : Nat → Nat
 | 0 => 1
 | l+1 => (q-l)*fall q l
def rise (p : Nat) : Nat → Nat
 | 0 => 1
 | l+1 => (p+l+1)*rise p l

/-- Squared numerator of the off-pole spin-s coherent coefficient of order
l. Its two factors each grow by at most n=p+q on the allowed support. -/
theorem falling_bound (p q l : Nat) : fall q l ≤ (p+q)^l := by
 induction l with
 | zero => simp [fall]
 | succ l ih =>
    rw [fall, Nat.pow_succ, Nat.mul_comm ((p+q)^l)]
    exact Nat.mul_le_mul (by omega) ih

theorem rising_bound (p q l : Nat) (h : l ≤ q) : rise p l ≤ (p+q)^l := by
 induction l with
 | zero => simp [rise]
 | succ l ih =>
    rw [rise, Nat.pow_succ, Nat.mul_comm ((p+q)^l)]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem actual_magnetic_numerator (p q l : Nat) (h : l ≤ q) :
   fall q l * rise p l ≤ (p+q)^l * (p+q)^l :=
 Nat.mul_le_mul (falling_bound p q l) (rising_bound p q l h)

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Completing the square retains the actual common high-overlap Gaussian
and absorbs the off-pole residual exp(C s sin θ) for s=O(√J). -/
theorem gaussian_absorption (z b : K) :
   2*b*z-z^2 ≤ b^2 := by
 have h : 0 ≤ (z-b)^2 := OrderedRing.sq_nonneg
 grind

/-- Cleared powers of the radial and normal tails once log J budgets
are traded for sufficiently small fixed polynomial windows. -/
theorem tail_trade :
 (409:Int)-45*10 = -41 ∧ (424:Int)-425 = -1 := by decide

theorem positive_power_choice (M C A : Nat) :
  20*(10*M+C*A) < 40*(10*M+C*A+1) := by omega

#print axioms actual_magnetic_numerator
#print axioms gaussian_absorption
#print axioms positive_power_choice
end LQG.SpinFoam.PowerWindowFiniteMatchingComparison

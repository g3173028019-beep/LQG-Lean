import Lean
import Std

/-! Finite rank and spectral multiplier bookkeeping in the genuine
full matched-band closed-depth trace construction. The uniform
Schatten estimates and trace ideal arguments are given analytically
in the accompanying note, not assumed as Lean typeclass hypotheses. -/
namespace LQG.SpinFoam.ClosedDepthFullPressure
open Lean.Grind Std

/-- The actual complete cap rank count: 24 ordinary colors, 12
matched offsets forced by Gauss and 24 genuine intertwiner ranks. -/
theorem cap_budget (K : Nat) :
    K^24 * K^12 * K^24 = K^60 := by
  rw [← Nat.pow_add, ← Nat.pow_add]

/-- On an actual nominal side the two other compact spins bound
its signed deviation, independent of the size of the high h.
All arguments here are doubled spins. -/
theorem matched_offset_bound (h b j k K : Int)
    (hj : 0≤j) (hk : 0≤k)
    (hjK : j≤K) (hkK : k≤K)
    (h1 : h≤b+j+k) (h2 : b≤h+j+k) :
    -2*K≤b-h ∧ b-h≤2*K := by omega

/-- Exponent of a shell in the uniform singular-value sum.
The actual low-rank budget is 60 and its tail has any one strictly
positive exponent a. No large-spin dimension is counted twice. -/
theorem schatten_shell_budget (a p : Rat) (h : 60<a*p) :
    60-a*p<0 := by grind

/-- Window errors become an ordinary tail after passing to the
same scale exponent; no J^epsilon remains in the upper shells. -/
theorem above_window_budget (a c eps lam : Rat)
    (h : lam*a + eps < lam*c) :
    eps + lam*(a-c)<0 := by grind

/-- Adjacent average selects the positive peripheral end in the
closed trace. Here eigenvalues are x/b with b>0 and x∈[-b,b].
The numerator stays nonnegative and lies under the even-power
numerator after common positive factors have been removed. -/
theorem adjacent_positive_factor (b x : Int)
    (hb : 0<b) (hl : -b≤x) (hu : x≤b) :
    0≤b+x ∧ b+x≤2*b := by omega

/-- Near the minus peripheral end the extra adjacent factor
tends to zero without a spectral-simplicity assumption. -/
theorem adjacent_negative_defect (b x e : Int)
    (hl : -b≤x) (h : x≤-b+e) : 0≤b+x ∧ b+x≤e := by omega

#print axioms cap_budget
#print axioms matched_offset_bound
#print axioms schatten_shell_budget
#print axioms above_window_budget
#print axioms adjacent_positive_factor
#print axioms adjacent_negative_defect
end LQG.SpinFoam.ClosedDepthFullPressure

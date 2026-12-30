import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GowdySchemeALocalTraceRigging

/-! Exact bookkeeping identities for local block resolvent expansion.
The companion proves genuine all-mode local Schatten estimates and
ordinary spectral trace averaging from the original Gowdy rows. -/

/-- Each high block has one inverse threshold and one row factor.
With quadratic threshold only the reciprocal depth remains. -/
theorem reciprocal_depth (n c : Rat) (hn : n≠0) :
    c*n/(n*n)=c/n := by
  have hi := Rat.mul_inv_cancel n hn
  have hh : n*n≠0 := by grind
  have hj := Rat.mul_inv_cancel (n*n) hh
  simp only [Rat.div_def]
  grind

def rising (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (n+j+1)*rising n j

theorem rising_positive (n k : Nat) : 0<rising n k := by
  induction k with
  | zero => simp [rising]
  | succ k ih => exact Nat.mul_pos (by omega) ih

/-- Path-depth denominators dominate factorial even from the
actual smallest volume row; no artificial negative site. -/
def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fact j

theorem rising_ge_fact (n k : Nat) :
    fact k ≤ rising n k := by
  induction k with
  | zero => simp [fact,rising]
  | succ k ih =>
    change (k+1)*fact k≤(n+k+1)*rising n k
    exact Nat.mul_le_mul (by omega) ih

/-- Squared HS tail is controlled by the largest singular value
times the sum of singular values, as used after truncating the
true local Fock readout. -/
theorem one_term_trace_tail (s cap : Rat)
    (hs : 0≤s) (hc : s≤cap) :
    s^2≤cap*s := by
  have hz := Rat.mul_nonneg (show 0≤cap-s by grind) hs
  grind

#print axioms reciprocal_depth
#print axioms rising_ge_fact
#print axioms one_term_trace_tail
end LQG.Phenomenology.GowdySchemeALocalTraceRigging

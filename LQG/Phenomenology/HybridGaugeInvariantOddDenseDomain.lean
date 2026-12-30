import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantOddDenseDomain

/-! Exact parity and weighted-difference arithmetic for the
literal odd MS coefficient's dense domain in the original lattice.
The genuine Hardy and spectral graph estimates are analytic. -/

/-- After writing d_n=χ_n/n, the weighted difference has this
exact reduced row, without a continuum derivative replacement. -/
theorem weighted_difference_identity (n u v : Rat)
    (hn : n≠0) (hn1 : n+1≠0) :
    (n*(n+1))*(v/(n+1)-u/n)=n*(v-u)-u := by
  have hi := Rat.mul_inv_cancel n hn
  have hj := Rat.mul_inv_cancel (n+1) hn1
  simp only [Rat.div_def]
  grind

/-- Constructive one-functional correction preserving the
finite support of a real reduced coefficient list. -/
theorem neutral_correction (charge chargeStar : Rat)
    (h : chargeStar≠0) :
    charge-(charge/chargeStar)*chargeStar=0 := by
  have hi := Rat.mul_inv_cancel chargeStar h
  simp only [Rat.div_def]
  grind

/-- The two parity endpoints telescope under the actual Λ row. -/
def stepTwoFlux (s : Nat → Rat) (n : Nat) : Rat :=
    s (2*(n+1))-s (2*n)

def cumulativeFlux (s : Nat→Rat) : Nat→Rat
  | 0 => 0
  | n+1 => cumulativeFlux s n + stepTwoFlux s n

theorem telescoping (s : Nat→Rat) (n : Nat) :
  cumulativeFlux s n = s (2*n)-s 0 := by
  induction n with
  | zero => simp [cumulativeFlux] <;> grind
  | succ n ih =>
    simp only [cumulativeFlux, stepTwoFlux, ih]
    grind

theorem finite_odd_compatibility (s : Nat→Rat) (n : Nat)
    (hl : s 0=0) (hr : s (2*n)=0) :
    cumulativeFlux s n=0 := by
  rw [telescoping,hl,hr]
  grind

#print axioms weighted_difference_identity
#print axioms neutral_correction
#print axioms finite_odd_compatibility
end LQG.Phenomenology.HybridGaugeInvariantOddDenseDomain

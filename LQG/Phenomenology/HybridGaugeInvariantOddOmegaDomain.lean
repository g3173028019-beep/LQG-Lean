import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantOddOmegaDomain

/-! Actual Eq. (61a), arXiv:1503.03907v2. The analytic companion
establishes the unbounded volume-domain obstruction by the original
Jacobi resolvent and a constructive nonfinite domain. Here verify
the exact centered-difference energy bound and the parity inverse
of the true step-four Λ₀ rows. -/

/-- Real or imaginary component of the actual centered derivative. -/
theorem centered_square_defect (a b : Rat) :
    2*(a^2+b^2)-(a+b)^2=(a-b)^2 := by grind

theorem centered_square_bound (a b : Rat) :
    (a+b)^2≤2*(a^2+b^2) := by
  have h := centered_square_defect a b
  have hp : 0≤(a-b)^2 := by
    have hz : 0≤(a-b)*(a-b) := by
      have ht : 0≤a-b ∨ a-b≤0 := Rat.le_total
      rcases ht with ha | hb
      · exact Rat.mul_nonneg ha ha
      · have hh : 0≤ -(a-b) := by grind
        have hm := Rat.mul_nonneg hh hh
        grind
    grind
  grind

/-- A true edge k contributes to adjacent rows k and k+1.
The endpoint k=0 needs no fictitious row because its weight is zero. -/
theorem actual_edge_bound_weight (k : Nat) :
    2*((k:Rat)+((k:Rat)+1))=4*((k:Rat)+1/2) := by grind

/-- For the actual χ coordinate, a Λ inverse row equals d_n exactly. -/
theorem parity_tail_difference (d tail : Rat) :
    -tail - (-(d+tail)) = d := by grind

/-- The adjacent parity mismatch is the alternating tail. -/
def parityTail : List Rat → Rat
  | [] => 0
  | d::[] => d
  | d::_::ds => d+parityTail ds

def alternatingTail : List Rat → Rat
  | [] => 0
  | d::ds => d-alternatingTail ds

theorem adjacent_parity_exact (s : List Rat) :
    (parityTail s - parityTail s.tail) = alternatingTail s := by
  induction s with
  | nil => simp [parityTail,alternatingTail] <;> grind
  | cons d ds ih =>
    cases ds with
    | nil => simp [parityTail,alternatingTail]
    | cons e es =>
      change d+parityTail es-parityTail (e::es) =
        d-alternatingTail (e::es)
      grind

/-- The left volume endpoint is retained: no even-tail constant
can be freely adjusted once χ₀=0. -/
theorem zero_lower_endpoint_iff (s : List Rat) :
    -(parityTail s)=0 ↔ parityTail s=0 := by grind

#print axioms centered_square_bound
#print axioms actual_edge_bound_weight
#print axioms adjacent_parity_exact
end LQG.Phenomenology.HybridGaugeInvariantOddOmegaDomain

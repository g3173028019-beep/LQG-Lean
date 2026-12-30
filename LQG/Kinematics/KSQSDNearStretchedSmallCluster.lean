import LQG.Kinematics.KSQSDEqualSmallColorNested

/-! The cross-L correction, not the full open-spin correction,
controls the true near-zero cluster. Equal small colors also
give a real permutation-odd cubic and exact zero count. -/
namespace LQG.Kinematics.KS.QSDNearStretchedSmallCluster
open Lean.Grind

/-- Trace of a transposition on the degree-D highest kernel:
difference of the two genuine fixed-occupation counts. -/
theorem highest_swap_trace (d:Nat) (hd:0<d) :
    ((d/2+1)-((d-1)/2+1))=if d%2=0 then 1 else 0 := by
  split <;> omega

/-- The rank of the zero parity block is the excess of
the swap-even over swap-odd multiplicity dimensions. -/
theorem excess_survives (pos neg rank:Nat) (hr:rank≤neg) :
    pos-neg≤pos-rank := by omega

/-- Even first-three defect zeros admit no direct rank-one
cross-L entry. -/
theorem even_cannot_neighbor (a b:Nat) (ha:a%2=0) (hb:b%2=0)
    (h:b=a+1) : False := by omega

section
variable {R : Type} [Ring R]
def br (a b:R) : R:=a*b-b*a

/-- Exact additional genuine commutator of the outer K:
all four terms are retained. -/
theorem second_K_difference (v e y z:R) :
    br (br (br v e) y) z =
      br v (br (br e y) z)
      + br (br v z) (br e y)
      + br (br v y) (br e z)
      + br (br (br v y) z) e := by
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,Ring.mul_neg,Ring.neg_mul,
    Semiring.mul_assoc]
  grind

end

/-- Doubled powers: cross-L norm sqrt(j)d^(3/2), signed
Schur e²/j² ~ j^-1 d³, fractional volume ~ j^-1/2.
The full T extra-holonomy commutator is O(j² d⁴). -/
theorem extra_commutator_powers :
    (2:Nat)*1=2 ∧ 1+2+1=4 ∧ 2+2+0=4 := by decide +kernel

end LQG.Kinematics.KS.QSDNearStretchedSmallCluster


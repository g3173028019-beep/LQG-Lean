import LQG.Kinematics.KSQSDTemporaryZeroCluster

/-! For a genuine multiple-open-spinor temporary cubic, the
true zero cluster is governed by a second-order signed operator
on the old closed-like zero branches. The analytic norm and
spectral estimates are in the companion note, not asserted here. -/
namespace LQG.Kinematics.KS.QSDTemporaryZeroEffective
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- Exact invariant graph substitution for the temporary
zero cluster. The inverse acts on the nonzero complement. -/
theorem graph_first_order_error (a r e f b c : R)
    (hi:r*a=1) (h:a*b+e*b+f=b*c*b) :
    b+r*f= r*(b*c*b-e*b) := by
  have h' : a*b+f=b*c*b-e*b := by
    calc
      a*b+f = (a*b+e*b+f)-e*b := by grind
      _ = b*c*b-e*b := by rw [h]
  rw [← h', Semiring.left_distrib, ← Semiring.mul_assoc, hi, Semiring.one_mul]

/-- Normalizing the invariant graph before its compression
requires only a bounded low-cluster operator, not the large
nonzero-complement norm. -/
theorem graph_compression_cancellation (a e f c b d : R)
    (h:a*b+e*b+f=b*c*b) :
      c*b+d*f+d*(a*b+e*b)=c*b+d*b*c*b := by
  calc
    c*b+d*f+d*(a*b+e*b)=c*b+d*(a*b+e*b+f) := by
      simp only [Semiring.left_distrib]; grind
    _ = c*b+d*b*c*b := by rw [h]; simp only [Semiring.mul_assoc]

/-- Once the first-order zero-block vanishes, the effective
second-order operator is a two-wing Schur term. -/
theorem second_order_effective (r f c b residual : R)
    (h:b= -(r*f)+residual) :
    c*b= -(c*r*f)+c*residual := by
  rw [h,Semiring.left_distrib,Ring.mul_neg, Semiring.mul_assoc]

end

/-- Two rank-one angular insertions can connect old zero
branches separated by at most two steps. -/
theorem two_rank_one_steps (d k e : Int)
    (h₁:-1≤k-d) (h₂:k-d≤1) (h₃:-1≤e-k) (h₄:e-k≤1) :
    -2≤e-d ∧ e-d≤2 := by omega

/-- Distinct even defects connected in second order must
be genuine consecutive even defects. -/
theorem even_zero_chain (d e : Nat) (hd:d%2=0) (he:e%2=0)
    (h:d<e) (hgap:e≤d+2) :
    e=d+2 := by omega

/-- The intermediate first-three defect is fixed for an
off-diagonal effective entry between consecutive zeros. -/
theorem intervening_defect (d k e : Nat)
    (h:e=d+2) (h₁:k≤d+1) (h₂:e≤k+1) :
    k=d+1 := by omega

end LQG.Kinematics.KS.QSDTemporaryZeroEffective


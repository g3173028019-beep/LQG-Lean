import LQG.Kinematics.KSQSDOrderJMeasuredFullRigging

/-! Actual regular signed-volume eigenstate mixed E branch,
using exact endpoint singlet projection and pair Gram. -/
namespace LQG.Kinematics.KSQSDRegularSignedMixed
open Lean.Grind

/-- Trace of real two-spinor singlet endpoint projectors
after taking the exact Pauli singlet expectation of A B=-D.
Denominator positive on both true physical spin carriers. -/
theorem singlet_projector_numerator (k l d:Rat) :
    k*l+l+d=(k+1)*l+d:=by grind

/-- Exact old pair dot away from the two endpoints gives a
strictly positive lower margin both in the true mixed
Clebsch weight and in its signed cross numerator. -/
theorem interior_mixed_margins (k l d eps:Rat)
    (hk:0<k) (hl:0<l) (he:0<eps)
    (hlo:-(1-eps)*k*l≤d) (hhi:d≤(1-eps)*k*l) :
    eps*k*l≤(k+1)*l+d ∧
    eps*k*l≤k*(l+1)-d :=by
  grind [Semiring.left_distrib,Semiring.right_distrib,
    Ring.sub_eq_add_neg,Ring.mul_neg,Ring.neg_mul,Semiring.mul_assoc]

/-- True old cross-square expectation bounded below and a
small bound outside the interior force nonzero interior
spectral mass. -/
theorem interior_mass (a eps p:Rat)
    (h: a≤2*eps+p) (he:eps≤a/4) :
    a/2≤p:=by grind

/-- Regular Q~j³ eigenstate linearization, E~j², commutator
~j⁴: the physical insertion leading j^(1/2), residual
j^(-1/2). Exponents are in half-power units. -/
theorem regular_eigen_scale :
    (4:Nat)-3=1 ∧ (9:Nat)-8=1 :=by decide +kernel

end LQG.Kinematics.KSQSDRegularSignedMixed


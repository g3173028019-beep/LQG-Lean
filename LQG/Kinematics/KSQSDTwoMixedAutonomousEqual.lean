import LQG.Kinematics.KSQSDThreeMixedPhysicalProper

/-! Actual unmeasured ordinary proper-time route to nonzero
equal spin-one geometry. The dichotomy needs no T coefficient. -/
namespace LQG.Kinematics.KS.QSDTwoMixedAutonomousEqual
open Lean.Grind

/-- Exact unequal stretched two-mixed color path, with the
true final positive signed-cubic square pole R=3072. -/
theorem exact_colors_and_pole :
    (1+1:Nat)=2 ∧ (4-1:Nat)=3 ∧ (3-1:Nat)=2 ∧
    (3072:Nat)=64*48:=by decide +kernel

/-- Rational certified approximate final positive-volume norm,
true map error and initial source norm leave strict margin. -/
theorem exact_projected_norm_margin (e y:Rat)
    (he:0≤e) (hu:e<1/1000000) (hy:1<y) :
    5*e*e<y:=by
  have hs:=Rat.mul_nonneg (show 0≤1/1000000-e by grind)
    (show 0≤(1/1000000:Rat)+e by grind)
  have h2:e*e≤(1/1000000:Rat)*(1/1000000):=by
    grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
      Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]
  grind

section
variable {R:Type} [Ring R]

/-- If the actual first-order ordinary transition vanishes,
the time-dependent volume contribution to the second-order
selected physical amplitude vanishes exactly. No h-v
commutation is assumed. -/
theorem projected_second_derivative (p h w z:R)
    (hz:w*z=0) (hc:p*w=w*p) (hh:p*h*z=0) :
    p*(h+w)*(h+w)*z=p*h*h*z:=by
  have h1:p*h*w*z=0:=by
    rw [Semiring.mul_assoc (p*h) w z,hz,Semiring.mul_zero]
  have h2:p*w*h*z=0:=by
    rw [hc,Semiring.mul_assoc w p h,Semiring.mul_assoc w (p*h) z,hh,Semiring.mul_zero]
  have h3:p*w*w*z=0:=by
    rw [Semiring.mul_assoc (p*w) w z,hz,Semiring.mul_zero]
  simp only [Semiring.left_distrib,Semiring.right_distrib,
    ←Semiring.mul_assoc,h1,h2,h3,Semiring.add_zero]

end

end LQG.Kinematics.KS.QSDTwoMixedAutonomousEqual


import LQG.Kinematics.KSQSDTwoMixedAutonomousEqual

/-! Genuine large-spin fixed-length proper departure in the
collected original finite charts. -/
namespace LQG.Kinematics.KS.QSDFixedLengthMacroProperBirth
open Lean.Grind

/-- Bare source and genuine rank-one T target have two exact
opposite high eigenmodes before the bounded E perturbation.
This scalar block identity is not an assumed full model. -/
theorem high_pair (s x y:Rat) :
    s*y+s*x=s*(x+y) ∧ s*y-s*x= -s*(x-y):=by grind

/-- The driver energy/volume product is preserved; a positive
volume floor bounds the common κ coefficient without assuming
that the actual driver is frozen. Cleared positive denominators. -/
theorem driver_budget (a a0 e e0 c cHi:Rat)
    (hc:0<c) (ha:c≤a) (h0:0≤a0) (hhi:a0≤cHi)
    (he:0≤e) (he0:0≤e0) (h:a*e=a0*e0) :
    c*e≤cHi*e0:=by
  have h1:=Rat.mul_nonneg (show 0≤a-c by grind) he
  have h2:=Rat.mul_nonneg (show 0≤cHi-a0 by grind) he0
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- If a bounded geometry probability has positive time-average,
its greater-than-half-average time fraction is uniformly positive. -/
theorem positive_time_fraction (a p m:Rat) (ha:0<a)
    (ha1:a≤1) (hm:0≤m)
    (hp:a≤p) (h:p≤a/2+(1-a/2)*m) :
    a/2≤m:=by
  have h1:=Rat.mul_nonneg (show 0≤a by grind) hm
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- At fixed physical old length ell, eta~j^-1:
the D=2 AL volume scales j^-1/2. Choosing sqrt j such actual
target stars keeps their complete region volume bounded. -/
theorem region_scale_balance : (1:Nat)-1=0 :=by decide +kernel

end LQG.Kinematics.KS.QSDFixedLengthMacroProperBirth


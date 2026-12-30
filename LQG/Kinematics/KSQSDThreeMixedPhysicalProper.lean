import LQG.Kinematics.KSQSDThreeMixedEqualColorChain

/-! Physical band local Lueders compatibility and true ordered
equal-color proper-time route in the collective original chart. -/
namespace LQG.Kinematics.KS.QSDThreeMixedPhysicalProper
open Lean.Grind

section
variable {R:Type} [Ring R]
/-- Exact compression defect of a genuine local projection:
it measures only the actual positive-band leakage. -/
theorem compressed_projection_defect (p q:R)
    (hp:p*p=p) (hq:q*q=q) :
    p*q*p-(p*q*p)*(p*q*p)=p*q*(1-p)*q*p:=by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,Semiring.one_mul,Semiring.mul_one,
    ←Semiring.mul_assoc]
  have h1:p*q*q*p=p*q*p:=by
    rw [Semiring.mul_assoc p q q,hq]
  have h2:p*q*p*p*q*p=p*q*p*q*p:=by
    rw [Semiring.mul_assoc (p*q) p p,hp]
  grind

end

/-- On the positive effect spectrum x=u², the actual sqrt-effect
minus effect norm is no larger than its compression defect. -/
theorem luders_scalar_bound (u:Rat) (hl:0≤u) (hu:u≤1) :
    (u-u*u)*(u-u*u)≤u*u-u*u*u*u:=by
  have h1:=Rat.mul_nonneg hl (show 0≤1-u by grind)
  have h2:=Rat.mul_nonneg (Rat.mul_nonneg hl hl) h1
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- The nonzero three-step coefficient has strictly dominating
cubic term at sufficiently small positive proper displacement. -/
theorem route_margin (c e t:Rat) (hc:0<c) (he:0≤e) (ht:0<t)
    (h:2*e*t≤c) :
    0<c*t*t*t-e*t*t*t*t:=by
  have hh:0<c-e*t:=by grind
  have hpos:=Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hh ht) ht) ht
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,Semiring.mul_assoc]

end LQG.Kinematics.KS.QSDThreeMixedPhysicalProper


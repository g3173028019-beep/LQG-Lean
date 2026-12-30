import Std.Tactic

/-! Normal-plane transport on the actual nondegenerate spacelike
radial hinges of the original uniform Lorentzian strip. The companion
proves exact orientation and gives the genuine boost holonomy. -/
namespace LQG.SpinFoam.UniformStripRadialHolonomy
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Normal projection Gram, after clearing the positive hinge
direction norm alpha. The equator-plane inverse Gram identity is
the hypothesis on the actual projection foot. -/
theorem normal_gram_det (A B C p q alpha t tau:K)
    (hq:A*q^2+B*p^2-2*C*p*q=t*(A*B-C^2))
    (ha:alpha=t-tau^2):
    (alpha*A-p^2)*(alpha*B-q^2)-(alpha*C-p*q)^2
       = -alpha*tau^2*(A*B-C^2) := by
  have h : (alpha*A-p^2)*(alpha*B-q^2)-(alpha*C-p*q)^2
      = alpha^2*(A*B-C^2)-alpha*(A*q^2+B*p^2-2*C*p*q) := by grind only
  rw [hq] at h
  grind only

/-- The positive foot-weight combination of projected outer rays
is timelike; this is its norm after clearing alpha. -/
theorem foot_projection (alpha t tau:K) (ha:alpha=t-tau^2):
    alpha*t-t^2= -t*tau^2 := by grind only

theorem foot_projection_negative (alpha t tau:K) (ha:alpha=t-tau^2)
    (ht:0<t) (hT:0<tau) : alpha*t-t^2<0 := by
  have pp:=OrderedRing.mul_pos hT hT
  have p:=OrderedRing.mul_pos ht pp
  have h:=foot_projection alpha t tau ha
  grind

/-- Two actual consecutive opposite-ray normal frame changes
B(theta)=[[-cosh theta,-sinh theta],[sinh theta,cosh theta]]
multiply to the proper Lorentz boost of the difference angle. -/
theorem consecutive_frames (c d s t:K):
    (-c)*(-d)+(-s)*t=c*d-s*t ∧
    (-c)*(-t)+(-s)*d=c*t-s*d ∧
    s*(-d)+c*t=c*t-s*d ∧
    s*(-t)+c*d=c*d-s*t := by
  repeat constructor <;> grind only

/-- With opposite future conventions of two genuine neighboring
cells, boost magnitudes add, rather than cancel. -/
theorem opposite_future_pair (c d s t:K):
    c*(-t)-s*d= -(c*t+s*d) ∧
    c*d-s*(-t)=c*d+s*t := by constructor <;> grind only

theorem four_sector_rapidity (a b c d:K)
    (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d):
    -(-a)+b-(-c)+d=a+b+c+d ∧ 0<a+b+c+d := by
  constructor <;> grind

theorem six_sector_rapidity (a b c d e f:K)
    (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d) (he:0<e) (hf:0<f):
    -(-a)+b-(-c)+d-(-e)+f=a+b+c+d+e+f ∧ 0<a+b+c+d+e+f := by
  constructor <;> grind

end LQG.SpinFoam.UniformStripRadialHolonomy

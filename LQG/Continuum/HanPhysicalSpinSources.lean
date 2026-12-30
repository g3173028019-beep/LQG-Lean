import Init.Grind
/-! Retaining the signed transfer under a measured face-source requires
positive Gram coefficients, not merely a positive pointwise weight.
Finite convex polynomials in the actual fundamental row supply both. -/
namespace LQG.Continuum.MeasuredSpinSource
open Lean.Grind Std
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]
def step (a t:R):R:=1-a+a*t
/-- Coefficients are nonnegative, pointwise values are in [0,1]
even for a spin-half trace of -1. -/
theorem positive_linear {a t:R}(ha:0≤a)(hb:2*a≤1)(lo:-1≤t)(hi:t≤1):
 0≤1-a ∧ 0≤step a t ∧ step a t≤1:=by
 have A:=OrderedRing.mul_le_mul_of_nonneg_left lo ha
 have B:=OrderedRing.mul_le_mul_of_nonneg_left hi ha
 unfold step;grind
/-- Squaring the row BEFORE taking powers retains the same feature
polynomial regardless of central sign. -/
theorem positive_square {a t:R}(ha:0≤a)(hb:a≤1)(tl:0≤t*t)(tu:t*t≤1):
 0≤step a (t*t) ∧ step a (t*t)≤1:=by
 have A:=OrderedRing.mul_nonneg ha tl
 have B:=OrderedRing.mul_le_mul_of_nonneg_left tu ha
 unfold step;grind
/-- Exact conversion of the soft quadratic spin loss to the |row|
loss: the discrepancy is quadratic in u, not an O(1) contact mass. -/
theorem quadratic_gap (m r d u:R)(defU:u=m*(1-r))(defD:2*d=m*(1-r*r)):
 2*m*d=2*m*u-u*u:=by
 have H:=congrArg (fun z:R=>m*z) defD;rw [defU];grind
/-- Both signed central branches of the new soft flux count. -/
theorem center_branches (r h:R):
 (1-r)*h=h*(1-r) ∧ (1-(-r))*h=2*h-h*(1-r):=by grind
#print axioms positive_linear
#print axioms positive_square
#print axioms quadratic_gap
end LQG.Continuum.MeasuredSpinSource

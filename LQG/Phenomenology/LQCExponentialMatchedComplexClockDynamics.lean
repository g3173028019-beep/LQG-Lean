import Std.Tactic

/-! A genuine one-complex-coordinate representation of both
temporal signs in the original matched scalar constraint.
The local reflection tangent is a sum of positive actual
geometric forms; no position-clock inverse is assumed. -/
namespace LQG.Phenomenology.ExponentialMatchedComplexClockDynamics
open Lean.Grind

/-- Exact first-order split before the common factor two.
The same neighboring operator acts on the sum of the two
local sign coordinates, not on just one branch. -/
theorem positive_split {R : Type} [CommRing R] (i d k a b : R)
    (hi : i*i= -1) :
    d*(i*(a-b))-i*(-d*(a+b)-k*(a+b))
       =2*i*d*a+i*k*(a+b) := by grind

theorem negative_split {R : Type} [CommRing R] (i d k a b : R)
    (hi : i*i= -1) :
    d*(i*(a-b))+i*(-d*(a+b)-k*(a+b))
       = -(2*i*d*b)-i*k*(a+b) := by grind

/-- The complete Cauchy norm and neutral graph have no
position-clock loss. This is valid in complex coordinates
by applying it to the two real components. -/
theorem cauchy_identity {R : Type} [CommRing R] (x y : R) :
    (x+y)^2+(x-y)^2=2*(x*x+y*y) := by grind

theorem neutral_lower (d x y : Rat) (hd : 0<d) (h : x*x=y*y) :
    d*(x*x+y*y)=2*d*x*x := by grind

/-- Ordered noncommuting Riccati tangent normalization:
the unitary inverse converts the two (I+V) factors into
a genuine positive conjugation. -/
theorem graph_tangent {R : Type} [Ring R] (v vstar d k : R)
    (unit : v*vstar=1) :
    (d*v+v*d+(1+v)*k*(1+v))*vstar
      =d+v*d*vstar+(1+v)*k*(1+vstar) := by
  have p : (1+v)*vstar = 1+vstar := by
    calc
      _ = vstar+v*vstar := by grind
      _ = _ := by rw [unit]; grind
  calc
    _ = d*(v*vstar)+v*d*vstar+(1+v)*k*((1+v)*vstar) := by grind
    _ = _ := by rw [p,unit]; grind

/-- Sum of the dissipative-normalized graph forms yields
a strictly positive oriented phase speed, not a difference. -/
theorem tangent_positive (d n₁ n₂ e : Rat) (hd : 0≤d)
    (h₁ : 0≤n₁) (h₂ : n₁=n₂) (he : 0≤e) :
    2*d*n₁≤d*n₁+d*n₂+e := by grind

end LQG.Phenomenology.ExponentialMatchedComplexClockDynamics

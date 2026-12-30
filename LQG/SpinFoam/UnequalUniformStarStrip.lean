import Std.Tactic
/-! Genuine common-link Lorentzian strip between two distinct
uniform regular macro-star area caps. Exact squared-area identities
and the convex radix graph; the actual metric/quantized reach
argument is supplied in the companion. -/
namespace LQG.SpinFoam.UnequalUniformStarStrip
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The true equatorial shared triangle with sides s,s,D.
Same expression with D=u gives the cap's nonmatched area. -/
theorem equal_side_heron (s D:K) :
    (2*(s*s+s*D+s*D)-(s^2+s^2+D^2))/16=D*(4*s-D)/16 := by grind only

/-- Genuine longitudinal triangle P-Q-i with distinct squared
cap spokes u,v and common P-Q squared length 4S. -/
theorem unequal_radial_heron (u v S:K):
    (2*(u*v+4*S*u+4*S*v)-(u^2+v^2+(4*S)^2))/16
       =S*(u+v)/2-S^2-(u-v)^2/16 := by grind only

theorem swap_endpoints (u v S:K):
    S*(u+v)/2-S^2-(u-v)^2/16 =
    S*(v+u)/2-S^2-(v-u)^2/16 := by grind only

/-- At fixed shared metric s, the middle radius as a function of
S is sqrt(S*(u+v)/2-S²-(u-v)²/16); its second derivative
numerator reduces to -u*v. -/
theorem middle_derivative_square (u v S x:K)
    (h:x^2=S*(u+v)/2-S^2-(u-v)^2/16):
    ((u+v)/2-2*S)^2+4*x^2=u*v := by grind only

theorem unequal_graph_numerator (u v s S x y:K)
    (hu:0<u) (hv:0<v) (hs:0<s) (hx:0<x) (hy:0<y)
    (h1:(u+v)/2<2*S) (h2:2*S<s):
    0<s^2*(2*S-(u+v)/2)*x^2+u*v*(s-2*S)*y^2 := by
  have ss:=OrderedRing.mul_pos hs hs
  have uv:=OrderedRing.mul_pos hu hv
  have xx:=OrderedRing.mul_pos hx hx
  have yy:=OrderedRing.mul_pos hy hy
  have p:=OrderedRing.mul_pos ss (show 0<2*S-(u+v)/2 by grind)
  have q:=OrderedRing.mul_pos uv (show 0<s-2*S by grind)
  have p':=OrderedRing.mul_pos p xx
  have q':=OrderedRing.mul_pos q yy
  grind

#print axioms unequal_radial_heron
#print axioms middle_derivative_square
#print axioms unequal_graph_numerator
end LQG.SpinFoam.UnequalUniformStarStrip

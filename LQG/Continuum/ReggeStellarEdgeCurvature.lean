import Init.Grind
/-! A new edge across one original, non-null curved spacetime hinge
measures the complete original signed deficit under an isometric stellar
edge split. Only finite area calculus is encoded; see accompanying note
for the original four-dimensional Schlaefli/geometric assembly. -/
namespace LQG.Continuum.ReggeStellarEdgeCurvature
open Lean Grind
def gramArea16 (a b c : Rat) : Rat :=
    2*(a*b+b*c+c*a)-(a*a+b*b+c*c)

theorem signed_Heron_variation (a b c h : Rat) :
    gramArea16 a b (c+h)-gramArea16 a b c=2*(a+b-c)*h-h^2 := by
  unfold gramArea16
  grind

/-- a is the proper parent area; sigma is its plane's determinant sign.
Both daughter areas are positive and their fractions cancel separately. -/
theorem reconstructed_edge (a t sigma s u D1 D2 : Rat)
    (hn : t≠0) (hc : 1-t≠0)
    (left : 8*(t*a)*D1=sigma*(t*u))
    (right : 8*((1-t)*a)*D2=sigma*((1-t)*(s-u))) :
    8*a*(D1+D2)=sigma*s := by
  have l : t*(8*a*D1-sigma*u)=0 := by grind
  have r : (1-t)*(8*a*D2-sigma*(s-u))=0 := by grind
  have l1 := (Rat.mul_eq_zero.mp l).resolve_left hn
  have r1 := (Rat.mul_eq_zero.mp r).resolve_left hc
  grind

theorem fine_vacuum_detects_deficit (a sigma s deficit E : Rat)
    (non : s≠0) (orientation : sigma^2=1)
    (row : 8*a*E=sigma*s*deficit) (free : E=0) : deficit=0 := by
  have o : sigma≠0 := by intro z; subst sigma; grind
  have p : sigma*s*deficit=0 := by grind
  rcases Rat.mul_eq_zero.mp p with q|q
  · rcases Rat.mul_eq_zero.mp q with h|h <;> contradiction
  · exact q

/-- Error of a linear interpolant of plane squared norm on a segment.
Three distinct collinear vertices on a non-null edge cannot all be
equidistant from one and the same pseudo-circumcenter. -/
theorem squared_chord_power (t A B s : Rat) :
    (A+B*t+s*t^2)-((1-t)*A+t*(A+B+s))= -s*t*(1-t) := by grind

theorem anisotropic_rectangle_row (x y A D : Rat) (half : 2*A=x*y)
    (deriv : 8*A*D=x^2) (non : x≠0) : 4*y*D=x := by
  have q : x*(4*y*D-x)=0 := by grind
  have q' := (Rat.mul_eq_zero.mp q).resolve_left non
  grind

#print axioms reconstructed_edge
#print axioms fine_vacuum_detects_deficit
end LQG.Continuum.ReggeStellarEdgeCurvature

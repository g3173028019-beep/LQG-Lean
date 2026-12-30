import Std
/-! Curvature readout for a group-valued tetrahedron. The routed Gram
does not use the three-dimensional dot product for the exceptional edge.
All scalars below are the positive fundamental Wilson traces. -/
namespace LQG.Phenomenology.HorizonCurvedGramReadout
open Std Lean.Grind
variable {R : Type} [CommRing R]
/-- Determinant with diagonal A,B,C,D and remaining entries in lexical order. -/
def det4 (A B C D u v w t s r : R) : R :=
  A*B*C*D - (C*D*u^2 + B*D*v^2 + B*C*w^2 + A*D*t^2 + A*C*s^2 + A*B*r^2) +
  u^2*r^2 + v^2*s^2 + w^2*t^2 +
  2*(D*u*v*t + C*u*w*s + B*v*w*r + A*t*s*r) -
  2*(u*v*s*r + u*w*t*r + v*w*t*s)
def chart (a b c d x y w : R) : R :=
  x^2+y^2+w^2+x*y*w-(a*b+c*d)*x-(b*c+a*d)*y-(a*c+b*d)*w+
  a^2+b^2+c^2+d^2+a*b*c*d-4
def dx (a b c d x y w : R) : R := 2*x+y*w-a*b-c*d
def dy (a b c d x y w : R) : R := 2*y+w*x-b*c-a*d
def dw (a b c d x y w : R) : R := 2*w+x*y-a*c-b*d
/-- Four times the unnormalised patched Gram matrix. The exceptional
entry is deliberately the opposite routed w, not the bare AC trace. -/
def patched (a b c d x y w : R) : R :=
  det4 (4-a^2) (4-b^2) (4-c^2) (4-d^2) (a*b-2*x) (a*c-2*w)
    (a*d-2*y) (b*c-2*y) (b*d-2*w) (c*d-2*x)
set_option maxHeartbeats 1500000 in
theorem three_crossings (a b c d x y w : R) :
    patched a b c d x y w +
      16 * dx a b c d x y w * dy a b c d x y w * dw a b c d x y w =
    16 * chart a b c d x y w * (-(a*b*c*d)+x^2+y^2+w^2+x*y*w-4) := by
  dsimp [patched,det4,chart,dx,dy,dw]; grind
theorem on_character (a b c d x y w : R) (h : chart a b c d x y w = 0) :
    patched a b c d x y w =
      -(16 * dx a b c d x y w * dy a b c d x y w * dw a b c d x y w) := by
  have e := three_crossings a b c d x y w
  rw [h] at e
  grind
/-- Reversing two lifts cannot create curvature. -/
theorem even_lift (a b c d x y w : R) :
    dx (-a) (-b) c d x (-y) (-w) * dy (-a) (-b) c d x (-y) (-w) *
    dw (-a) (-b) c d x (-y) (-w) =
    dx a b c d x y w * dy a b c d x y w * dw a b c d x y w := by
  dsimp [dx,dy,dw]; grind
end LQG.Phenomenology.HorizonCurvedGramReadout
#print axioms LQG.Phenomenology.HorizonCurvedGramReadout.three_crossings
#print axioms LQG.Phenomenology.HorizonCurvedGramReadout.on_character

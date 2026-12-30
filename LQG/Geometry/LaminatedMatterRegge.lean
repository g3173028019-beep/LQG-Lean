import Std
namespace LQG.Geometry.LaminatedMatterRegge
open Lean.Grind
variable {R:Type} [CommRing R]
def det2 (a b c:R) : R := a*b-c*c
def mixed (a b c d e f:R) : R := a*e+b*d-2*c*f
def det3 (a b c d e f:R) : R := a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d
/-- Schur formula for the actual 3d one-dimensional laminate, including arbitrary transverse drift. -/
theorem schur (k m n p s t:R) :
  det3 k (m+k*s*s) (n+k*t*t) (-k*s) (-k*t) (p+k*s*t)
      = k*det2 m n p := by dsimp [det3,det2]; grind
/-- The determinant anomaly measures relative two-dimensional deviatoric strain. -/
theorem two_shapes (a b c d e f l:R) (h:det2 a b c=1) (g:det2 d e f=1) :
  det2 ((1-l)*a+l*d) ((1-l)*b+l*e) ((1-l)*c+l*f)-1
  = l*(1-l)*(mixed a b c d e f-2) := by
  dsimp [det2,mixed] at *; grind
/-- Explicit equal-volume, equal-face-area swapped tangential metrics with acoustic surplus. -/
theorem swapped (x y:R) (h:x*y=1) :
  (x+y)^2-4=(x-y)^2 := by grind
#print axioms schur
#print axioms two_shapes
end LQG.Geometry.LaminatedMatterRegge

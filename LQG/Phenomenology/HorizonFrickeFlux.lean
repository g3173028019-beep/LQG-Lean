import Std
/-! Four actual SU(2) loop traces: finite Fricke/Gram identity,
transported flux triple and finite-curvature Wilson response. Physical
trace is +2 cos, not the negative Kauffman skein character. -/
namespace LQG.Phenomenology.HorizonFrickeFlux
open Std Lean.Grind
variable {R:Type} [CommRing R]
def pair (a b u:R):R:=2*(a*b-u)
def close (a b c u v w t:R):R:=2*(a*b*c-c*u-a*v-b*w+t)
def gram (p q r u v w:R):R:=p*q*r+2*u*v*w-p*v^2-q*w^2-r*u^2
def fricke (a b c d x y z:R):R:=
  x^2+y^2+z^2+x*y*z-(a*b+c*d)*x-(b*c+a*d)*y-(a*c+b*d)*z+
  a^2+b^2+c^2+d^2+a*b*c*d-4
theorem closure_gram (a b c u v w t:R):
    fricke (2*a) (2*b) (2*c) (close a b c u v w t)
      (pair a b u) (pair b c v) (pair a c w)=
    4*(t^2-gram (1-a^2) (1-b^2) (1-c^2) u v w):=by
  dsimp [fricke,close,pair,gram];grind
theorem true_loop_reconstruction (a b c u v w t:R):
    2*close a b c u v w t+(2*a)*(2*b)*(2*c)-
    (2*c)*pair a b u-(2*a)*pair b c v-(2*b)*pair a c w=4*t:=by
  dsimp [close,pair];grind
theorem ordered_crossing_response (a b c u v w t:R):
    2*pair a c w+pair a b u*pair b c v-
    ((2*a)*(2*c)+(2*b)*close a b c u v w t)
    =4*(u*v-(1-b^2)*w-b*t):=by dsimp [pair,close];grind
/-- The caustic co-rotates by the middle holonomy angle. ax,az are
the perpendicular/parallel coordinates of the first normal and cz the
parallel component of the third. cp,sp are its two transverse parts. -/
theorem rotating_fold (b s ax az cz cp sp:R)(unit:b*b+s*s=1):
    (az*s)*(cz*s)-(1-b^2)*(az*cz+ax*cp)-b*(-s*ax*sp)
      =s*ax*(b*sp-s*cp):=by grind
end LQG.Phenomenology.HorizonFrickeFlux
#print axioms LQG.Phenomenology.HorizonFrickeFlux.closure_gram
#print axioms LQG.Phenomenology.HorizonFrickeFlux.ordered_crossing_response

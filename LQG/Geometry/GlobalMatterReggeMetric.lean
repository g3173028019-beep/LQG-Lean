import Std
namespace LQG.Geometry.GlobalMatterReggeMetric
open Lean.Grind
variable {R : Type} [CommRing R]
theorem work (k l m p q r a b c u v w : R) :
 (k+p+q)*a+(l+p+r)*b+(m+q+r)*c-p*(a+b-2*u)-q*(a+c-2*v)-r*(b+c-2*w) = k*a+l*b+m*c+2*(p*u+q*v+r*w) := by grind
def det (a b c:R):R:=a*c-b*b
theorem mix (p q a b c d e f:R): det (p*a+q*d) (p*b+q*e) (p*c+q*f)=p^2*det a b c+q^2*det d e f+p*q*(a*f+c*d-2*b*e):=by dsimp [det];grind
theorem strict (x y z:R): 2*(x^3+y^3+z^3-3*x*y*z)=(x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2):=by grind
theorem distorted_face (a b c:R)(h:a*c-b*b=1): (5*a+20*c)^2-400=(5*a-20*c)^2+400*b*b:=by grind
#print axioms work
#print axioms distorted_face
end LQG.Geometry.GlobalMatterReggeMetric

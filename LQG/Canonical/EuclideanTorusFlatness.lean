import Std
namespace LQG.Canonical.EuclideanTorusFlatness
open Lean.Grind Std
variable {R:Type} [Field R]
def mixed (a b c d x:R):R := a*c-b*d*x
def commScalar (a b c d x y:R):R := (mixed a b c d x)^2+(a*d*y)^2-(b*d*y)^2+(a*d*x+b*c)^2
theorem quaternion (a b c d x y:R)(h:a^2+b^2=1)(k:c^2+d^2=1)(axis:x^2+y^2=1):
 commScalar a b c d x y=1-2*(b*d*y)^2 := by
 unfold commScalar mixed
 calc
  _=(a^2+b^2)*(c^2+d^2*(x^2+y^2))-2*(b*d*y)^2 := by grind
  _= _ := by rw [axis,h]; grind
theorem fricke (a b c d x:R)(h:a^2+b^2=1)(k:c^2+d^2=1):
 1-(a^2+c^2+(mixed a b c d x)^2-2*a*c*mixed a b c d x)=b^2*d^2*(1-x^2) := by
 unfold mixed
 have q:1-a^2=b^2:=by grind
 have r:1-c^2=d^2:=by grind
 calc
  _=(1-a^2)*(1-c^2)-b^2*d^2*x^2 := by grind
  _= _ := by rw [q,r]; grind
theorem casimir (j:R):(2*j+1)^2-1=4*j*(j+1):=by grind
theorem jacobian (s x sn dx dth:R)(row:4*s^2*x*dx= -(sn*dth)):
 4*(x*(s^2*dx))= -(sn*dth) := by grind
#print axioms quaternion
#print axioms fricke
#print axioms casimir
end LQG.Canonical.EuclideanTorusFlatness

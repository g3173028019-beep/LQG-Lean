import Std
namespace LQG.Geometry.HelicalVacuumParticle
open Lean.Grind
variable {R : Type} [CommRing R]
def det (x y z a b c i j k : R) : R := x*(b*k-c*j)-y*(a*k-c*i)+z*(a*j-b*i)
theorem sameFaces (p c s : R) (h:c*c+s*s=1) :
 det 1 (p*c) (p*s) (p*c) 1 0 (p*s) 0 1=1-p*p := by
 have hm:=congrArg (fun x:R => p*p*x) h
 dsimp [det];grind
-- Four times the sectional curvature computed in the cyclic orthonormal
-- bracket frame via the Koszul connection. c is the third structure constant.
def sec4 (a b c : R) : R := 2*c*(a+b-c)-(b+c-a)*(c+a-b)
theorem ricci4 (a b c : R) : sec4 a b c+sec4 c a b=2*(a^2-(b-c)^2) := by dsimp [sec4];grind
theorem scalar4 (u v : R) : 2*(sec4 0 u v+sec4 u v 0+sec4 v 0 u) = -2*(u-v)^2 := by dsimp [sec4];grind
theorem bracketPoly (p s t : R) (h:p*p+s*s=1) :
 (p^2-s*t)*(s-t)-p^2*s = t*(s*t-1) := by
 have hm:=congrArg (fun x:R => t*x) h
 grind
theorem vacuum (r t : R) (h:r+6*t^2=0) : r+(3*t)^2-3*t^2=0 := by grind
theorem electricWitness (r e : R) (h:3*e=2*r) (nr:2*r≠0) : e≠0 := by
 intro eq;rw [eq] at h;grind
#print axioms sameFaces
#print axioms ricci4
#print axioms bracketPoly
end LQG.Geometry.HelicalVacuumParticle

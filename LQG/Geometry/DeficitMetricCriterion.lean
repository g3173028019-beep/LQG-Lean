import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.DeficitMetricCriterion
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
theorem tetra_wedges (u v w:V R):let t:=dot u (cross v w);cross (cross u v) (cross w u)=times (-t) u ∧ cross (cross u v) (cross v w)=times t v:=by dsimp only;constructor <;> simp only [cross,dot,times,V.mk.injEq] <;> grind
theorem triple (u v w:V R):dot (cross u v) (cross (cross v w) (cross w u))=(dot u (cross v w))^2:=by simp only [cross,dot];grind
theorem triangle (x y z a b c:R) (hy:x*y=a*b) (hz:x*z=a*c) (h:y*z=b*c):b*c*x^2=b*c*a^2:=by
 calc
  _=(x*y)*(x*z):=by rw [←h];grind
  _=_:=by rw [hy,hz];grind
theorem logs (a b c d e f:R) (ab:a+b=d) (bc:b+c=e) (ac:a+c=f):2*a=d+f-e ∧ 2*b=d+e-f ∧ 2*c=e+f-d:=by grind
#print axioms tetra_wedges
#print axioms triple
#print axioms triangle
end LQG.Geometry.DeficitMetricCriterion

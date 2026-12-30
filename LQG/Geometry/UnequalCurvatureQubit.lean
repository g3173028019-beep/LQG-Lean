import Std
namespace LQG.Geometry.UnequalCurvatureQubit
open Lean.Grind
variable {R:Type} [CommRing R]
structure Sym (R:Type) where
 a:R
 b:R
 d:R
def onV (u:Sym R) (v:R×R):R×R:=(u.a*v.1+u.b*v.2,u.b*v.1+u.d*v.2)
def skew (u v:Sym R):R:=(u.a-u.d)*v.b+(v.d-v.a)*u.b
theorem measured (u v:Sym R) (z:R×R):((onV u (onV v z)).1-(onV v (onV u z)).1,(onV u (onV v z)).2-(onV v (onV u z)).2)=(skew u v*z.2,-skew u v*z.1):=by apply Prod.ext <;> simp only [onV,skew] <;> grind
theorem wall (a b x y:R) (h:x*x=1) (j:y*y=1):(a*x-b*y)^2=(a-b)^2+2*a*b*(1-x*y):=by
 have s:=congrArg (fun t:R=>a^2*t) h;have t:=congrArg (fun t:R=>b^2*t) j;grind
theorem strict_derivative (x:R):x^2*(3*x^2-1)-(3-x^2)=3*(x^2-1)*(x^2+1):=by grind
#print axioms measured
#print axioms wall
end LQG.Geometry.UnequalCurvatureQubit

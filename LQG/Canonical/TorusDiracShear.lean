import Std
namespace LQG.Canonical.TorusDiracShear
open Lean.Grind Std
variable {R:Type} [Field R]
theorem fixedPhase (a b x y tau s:R):a*(x-tau*b*s)+b*(y+tau*a*s)=a*x+b*y := by grind
theorem jacobian (a b tau c:R):
 (1-tau*a*b*c)*(1+tau*a*b*c)-(-tau*b^2*c)*(tau*a^2*c)=1 := by grind
theorem orbitDet (a b m n j:Int):a*(n+j*b)-b*(m+j*a)=a*n-b*m := by grind
theorem mixedRow (r h pp pm mp mm:R):
 r*(pp+pm-mp-mm)-((r+h)*(pp-mp)+(r-h)*(pm-mm))= -h*(pp+mm-pm-mp) := by grind
theorem lie (a b c d sk ck sl cl:R):
 2*(-d*sk*cl-b*sl*ck)= -(b+d)*(sk*cl+ck*sl)+(b-d)*(sk*cl-ck*sl) ∧
 2*(c*sk*cl+a*sl*ck)=(a+c)*(sk*cl+ck*sl)-(a-c)*(sk*cl-ck*sl) := by constructor <;> grind
#print axioms fixedPhase
#print axioms jacobian
#print axioms orbitDet
#print axioms mixedRow
end LQG.Canonical.TorusDiracShear

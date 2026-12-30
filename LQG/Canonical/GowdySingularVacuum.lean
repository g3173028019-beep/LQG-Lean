import Std
namespace LQG.Canonical.GowdyFock
open Lean.Grind Std
variable {R:Type}[Field R]
def norm2(x y:R):R:=x^2+y^2
/-- In the massless annihilation variables, a single normalized oscillator has Bogoliubov norm one. -/
theorem wronskian(fr fi pr pi:R)(h:2*(fi*pr-fr*pi)=1):norm2 (fr-pi) (fi+pr)-norm2 (fr+pi) (fi-pr)=2:=by unfold norm2;grind
/-- Collinear extremal squeezes for the two-mode composition. -/
theorem squeeze(a x b y:R)(h:a^2-x^2=1)(q:b^2-y^2=1):(a*b+x*y)^2-(a*y+x*b)^2=1:=by
 have z:=congrArg (fun v:R=>v*(b^2-y^2)) h;grind
/-- Hankel logarithm's squared-momentum leading coefficient, before integration: π·π⁻²/8. -/
theorem coefficient(p v:R)(h:p*v=1):p*v^2=v:=by have q:=congrArg (fun t:R=>t*v) h;grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Telescoping upper and lower Riemann control for the integrated squared log. -/
theorem cubic(x y:R)(hy:0≤y)(hx:y≤x):3*(x-y)*y^2≤x^3-y^3 ∧ x^3-y^3≤3*(x-y)*x^2:=by
 have a:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=x-y)) (show 0≤x+2*y by grind)
 have b:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=x-y)) (show 0≤2*x+y by grind)
 constructor <;>grind
/-- Pair excitations stay in the residual physical momentum kernel. -/
theorem opposite(k n:Int):k*n+(-k)*n=0:=by grind
#print axioms wronskian
#print axioms squeeze
#print axioms cubic
end LQG.Canonical.GowdyFock

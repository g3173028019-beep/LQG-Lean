import Std
namespace LQG.Canonical.TorusTVContraction
open Lean.Grind Std
def phase (p q j:Int) : Int := -p*q+2*q*j
theorem cocycle (p q a b j:Int) : phase a b j+phase p q (j-a)-phase (p+a) (q+b) j=p*b-q*a := by unfold phase; grind
theorem reflection (p q j:Int):phase (-p) (-q) (-j)=phase p q j := by unfold phase; grind
theorem fixedTrace (p q j r s:Int)(fix:2*j=p+2*r*s):phase p q j=2*r*q*s := by
 have u:=congrArg (fun z:Int=>q*z) fix; unfold phase; grind
theorem invariant (p q a b n:Int):p*(b+n*q)-q*(a+n*p)=p*b-q*a := by grind
variable {R:Type} [Field R]
theorem midpoint (c s u v:R)(uv:u^2+v^2=1):c*(u^2-v^2)+2*s*u*v-c=2*v*(s*u-c*v) := by
 have z:=congrArg (fun x:R=>c*x) uv; grind
theorem unitDistance (a b c d:R)(x:a^2+b^2=1)(y:c^2+d^2=1):
 (a-c)^2+(b-d)^2=2-2*(a*c+b*d) := by grind
theorem coefficient : ((1:Rat)/6)*(1/2)^2=1/24 := by decide +kernel
#print axioms cocycle
#print axioms fixedTrace
#print axioms midpoint
#print axioms coefficient
end LQG.Canonical.TorusTVContraction

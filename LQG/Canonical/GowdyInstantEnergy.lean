import LQG.Canonical.GowdyEnergyTail
namespace LQG.Canonical.GowdyInstant
open Lean.Grind Std LQG.Canonical.GowdyEnergy
theorem instant_hankel:add (1/8,0) (i A)=(0,0) ∧ add (scale (1/8) A) (scale 2 (i B))=(0,-1/8) ∧ ((1:Rat)/4)*(1/8)^2=1/256:=by decide +kernel
variable {R:Type}[Field R]
theorem equal_ir(p q:R)(h:p*q=1):p*(2*q^2+2*q^2)=4*q:=by
 have k:=congrArg (fun v:R=>v*q) h;grind
theorem geometric3(n f2 f3:R)(s:f2=2*n^2)(t:f3=6*n^3):f3+3*f2+n-3*n*(f2+n)+2*n^3=n*(1+n)*(1+2*n):=by grind
theorem endpoint_eff(a b c s:R)(unit:c^2+s^2=1):((a-b)*c)^2+((a+b)*s)^2=a^2+b^2-2*a*b*(c^2-s^2):=by
 have x:=congrArg (fun t:R=>t*(a^2+b^2)) unit;grind
theorem tail5:((1:Rat)/256)*(2^5/5)=1/40:=by decide +kernel
#print axioms instant_hankel
#print axioms geometric3
#print axioms endpoint_eff
end LQG.Canonical.GowdyInstant

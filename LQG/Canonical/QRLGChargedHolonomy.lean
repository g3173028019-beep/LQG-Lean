import Std
namespace LQG.Canonical.QRLGAddress
open Lean.Grind Std
variable {R:Type}[Field R]
def radial(s d k:R):R:=s+2-d^2+k*(k+1)
/-- Subtract right j+1/2 non-highest channel; all interior angular factors match h_++. -/
theorem coefficient(s d k p c:R)(weight:p*(s+d+2)*(s-d+2)=radial s d k)
 (cg:(s-d+1)*c=(s-d+2)*p-1):(s+d+2)*(s-d+1)*c=(k-d)*(k+d+1):=by
 have h:=congrArg (fun z:R=>(s+d+2)*z) cg
 unfold radial at weight;grind
theorem denominator(s d:R):(s+d+2)*(s-d+1)=(s+1)*(s+2)-d*(d+1):=by grind
/-- Standard equatorial coherent recursion times the true spin raising coefficient. -/
theorem coherent_link(k d a b c:R)(rel:b*c=(k-d)*a):a*b*c=(k-d)*a^2:=by have h:=congrArg (fun z:R=>a*z) rel;grind
theorem paired(k d a:R):(k-d)*a+(k+d)*a=2*k*a:=by grind
/-- Difference of the upper second moment and lower squared first moment, denominators cleared. -/
theorem noise(s k:R): (s+2+k*(k+1))*((s+1)*(s+2))-k^2*((s+2)^2-k^2)=(s+1)*(s+2)^2+k*(s+1)*(s+2)-k^2*(s+2)+k^4:=by grind
#print axioms coefficient
#print axioms noise
end LQG.Canonical.QRLGAddress

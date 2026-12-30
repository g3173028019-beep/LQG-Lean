import Std
namespace LQG.Canonical.QRLGCharge
open Lean.Grind Std
variable {R:Type}[Field R]
/-- Highest weight fixes the rank-two coherent symbol from the actual Beta(2j+1,1) spherical moment. -/
theorem quadrupole(a:R):3*(a*(2*a+1)-2*(2*a-1))=a*(2*a+1)+2*(3*(a-1)^2-a*(a-1)):=by grind
/-- Cleared angular first moment, a=j+1, c=k(k+1), u the eigenvalue of ΣJ_i T J_i. -/
theorem first(a c u p:R)(adj:2*u=2*a*(a-1)-c)(polar:2*a^2*p=a^2-u):4*a^2*p=2*a+c:=by grind
def numerator(a p:R):R:=(1-p)*((4*a+1)*p-1)
/-- Exact variance in the rank-k sector after insertion of the quadratic coherent symbol. -/
theorem second(a p:R):let u:=a^2*(1-2*p);let l:=a*(a-1);
 3*a^2*(4*numerator a p+(2*a+1)^2*(1-2*p)^2)=a^2*(2*a+1)^2+12*u^2-6*u-4*l^2:=by dsimp [numerator];grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Var(P)≤p/(j+1), yielding relative concentration precisely when (j+1)p→∞. -/
theorem concentration(a p:R)(ha:0≤a)(hp:0≤p):a*numerator a p≤(2*a+1)^2*p:=by
 have h:=OrderedRing.sq_nonneg (a:=a*p)
 have k:=OrderedRing.mul_nonneg ha (OrderedRing.sq_nonneg (a:=p))
 have v:=OrderedRing.mul_nonneg ha hp
 unfold numerator;grind
#print axioms first
#print axioms second
#print axioms concentration
end LQG.Canonical.QRLGCharge

import Std
namespace LQG.Canonical.QRLGGauss
open Lean.Grind Std
theorem price(n r:Nat)(h:r<n):0<(r+1)*(n-r):=Nat.mul_pos (by omega) (by omega)
/-- All rows and columns of an SU2 midpoint intertwiner in the divided-power basis. -/
theorem schur {V:Type}[OfNat V 0](n m:Nat)(T:Nat→Nat→V)
 (raise:∀r,r<n→T (r+1) 0=0)(lower0:∀s,s<m→T 0 (s+1)=0)
 (lower:∀r s,r<n→s<m→T (r+1) (s+1)=T r s)(weight:n≠m→T 0 0=0):
 ∀s,s≤m→∀r,r≤n→T r s=if n=m ∧ r=s then T 0 0 else 0:=by
 intro s;induction s with
 | zero=>intro hs r hr;cases r with
         | zero=>by_cases h:n=m <;>simp [h,weight]
         | succ r=>simp [raise r (by omega)]
 | succ s ih=>intro hs r hr;cases r with
              | zero=>simp [lower0 s (by omega)]
              | succ r=>rw [lower r s (by omega) (by omega)];simpa using ih (by omega) r (by omega)
variable {R:Type}[Field R]
def n2(p:R×R):R:=p.1^2+p.2^2
def ov(p q:R×R):R×R:=(p.1*q.1+p.2*q.2,p.1*q.2-p.2*q.1)
def plus(p q:R×R):R×R:=(p.1+q.1,p.2+q.2)
theorem fidelity(a b c d:R×R):2*n2 (plus (ov a c) (ov b d))=(n2 a+n2 b)*(n2 c+n2 d)+(n2 a-n2 b)*(n2 c-n2 d)+4*((ov a b).1*(ov c d).1+(ov a b).2*(ov c d).2):=by unfold n2 plus ov;grind
/-- For d=2j+1, the upper and lower monomial integrals m=1/d,k=1/(d+1). -/
theorem haar(d m k:R)(hm:d*m=1)(hk:(d+1)*k=1):(d+1)*(d*(m-k))=1:=by
 have h:=congrArg (fun t:R=>t*(d+1)) hm
 have p:=congrArg (fun t:R=>t*d) hk
 grind
/-- Rodrigues formula: off-axis spin-half amplitude squared on the actual polarized edge. -/
theorem tilt(A v c s p:R)(unit:c^2+s^2=1)(prob:(A^2+v^2)*p=v^2*s^2):(A^2+v^2)*(1-p)=A^2+v^2*c^2:=by
 have t:=congrArg (fun x:R=>x*v^2) unit;grind
#print axioms schur
#print axioms fidelity
#print axioms haar
end LQG.Canonical.QRLGGauss

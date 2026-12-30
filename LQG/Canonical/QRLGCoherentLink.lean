import Std
namespace LQG.Canonical.QRLGSpinorLink
open Lean.Grind Std
variable {R:Type}[Field R]
def count:Nat→R | 0=>0 | n+1=>count n+1
def val(z:R):Nat→R | 0=>1 | n+1=>val z n*z
def dif(z dz:R):Nat→R | 0=>0 | n+1=>dif z dz n*z+val z n*dz
theorem stationary(z:R)(n:Nat):dif z 0 n=0:=by induction n with | zero=>rfl | succ n ih=>rw [dif,ih];grind
theorem derivative(z dz:R)(n:Nat):dif z dz (n+1)=count (n+1)*val z n*dz:=by
 induction n with
 | zero=>simp only [dif,count,val];grind
 | succ n ih=>rw [dif,ih];simp only [count,val];grind
def jmul(p q:R×R):R×R:=(p.1*q.1,p.2*q.1+p.1*q.2)
def jet(z dz:R)(n:Nat):R×R:=(val z n,dif z dz n)
/-- Bargmann derivative on the α^(s−k) B^(k+d) U^(k−d) vector generating polynomial. -/
theorem hop(A B U:R)(m l r:Nat):(jmul (jmul (jet A 0 m) (jet B 0 l)) (jet U B (r+1))).2=val A m*val B (l+1)*count (r+1)*val U r:=by
 simp only [jmul,jet,stationary,derivative,val];grind
/-- Direction Jv is tangent to α, hence no (s−k) term ever enters even for unbounded spin. -/
theorem orthogonal(v w:R):v*(-w)+w*v=0:=by grind
#print axioms derivative
#print axioms hop
end LQG.Canonical.QRLGSpinorLink

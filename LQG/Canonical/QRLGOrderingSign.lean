import Std
namespace LQG.Canonical.QRLGOrdering
open Lean.Grind Std
variable {R:Type}[Field R]
def first(f:Int→R)(n:Int):R:=f (n+1)-f (n-1)
/-- 16 s_(1/2)^4 on the n=2j lattice: even sublattice gives Δ⁴ at unit j. -/
theorem exact_stencil(f:Int→R)(n:Int):first (first (first (first f))) n=
 f (n+4)-4*f (n+2)+6*f n-4*f (n-2)+f (n-4):=by unfold first;grind
/-- Multiplier conjugating d_x^4 under x=e^t with x^(3/4) envelope. -/
theorem mellin(z:R):(4*z+3)*(4*z-1)*(4*z-5)*(4*z-9)=256*z^4-768*z^3+224*z^2+528*z-135:=by grind
def bump:List Rat:=[0,0,0,0,0,1,-5,10,-10,5,-1]
def ev:List Rat→Rat→Rat | [],_=>0 | a::p,x=>a+x*ev p x
theorem profile(x:Rat):ev bump x=x^5*(1-x)^5:=by simp only [bump,ev];grind
def derivAux(k:Nat):List Rat→List Rat | []=>[] | a::p=>((k:Rat)*a)::derivAux (k+1) p
def deriv(p:List Rat):List Rat:=derivAux 1 p.tail
/-- Integral of two monomials is exactly 1/(i+j+1). -/
def pairRow(i j:Nat)(x:Rat):List Rat→Rat | []=>0 | y::q=>x*y/((i+j+1:Nat):Rat)+pairRow i (j+1) x q
def pairFrom(i:Nat)(q:List Rat):List Rat→Rat | []=>0 | x::p=>pairRow i 0 x q+pairFrom (i+1) q p
def ip(p q:List Rat):Rat:=pairFrom 0 q p
theorem moments:0<ip bump bump ∧ 3*ip (deriv bump) (deriv bump)=70*ip bump bump ∧
 ip (deriv (deriv bump)) (deriv (deriv bump))=1520*ip bump bump:=by decide +kernel
theorem sign:((1520:Rat)/8^4-(7/8)*(70/3)/8^2-135/256)= -365/768 ∧ (-365/768:Rat)<0:=by decide +kernel
#print axioms exact_stencil
#print axioms moments
#print axioms sign
end LQG.Canonical.QRLGOrdering

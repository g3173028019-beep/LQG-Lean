import Std
namespace LQG.Geometry.VertexSectorFilter
open Lean.Grind
variable {R:Type} [CommRing R]
def gate (w:R) (f:Nat→R) : Nat→Nat→R | 0,n=>f n | k+1,n=>gate w f k n+w*gate w f k (n+1)
theorem mode (w z:R) (m n:Nat) : gate w (fun k=>z^k) m n=z^n*(1+w*z)^m := by
 induction m generalizing n with
 | zero => simp [gate] <;> grind
 | succ m ih => simp only [gate,ih,Semiring.pow_succ]; grind
theorem side (a b:R) : (1+a)^2+b^2+(1-a)^2+b^2=2*(1+a^2+b^2) := by grind
theorem lift (a b c d e:R) : a*(-b)*(-c)*(-d)*(-e)=a*b*c*d*e := by grind
theorem noise (u v:R) (h:64*v=49+15*u^2) : 2*(5+40*v)*(1-u^2)=(304+80*u^2)*(1-v) := by have h2:=congrArg (fun a:R=>a*u^2) h; grind
def cheb : Nat→Int | 0=>2 | 1=>1 | k+2=>cheb (k+1)-4*cheb k
theorem odd (n:Nat) : cheb (n+1)%2=1 := by
 induction n with
 | zero => decide
 | succ n ih => change (cheb (n+1)-4*cheb n)%2=1; omega
theorem minor : (5/4:Rat)^3*(1/4)=125/256 := by decide +kernel
#print axioms mode
#print axioms odd
end LQG.Geometry.VertexSectorFilter

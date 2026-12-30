import LQG.Canonical.ChangingSpinVirtualReturn
namespace LQG.Canonical.LowBlock.Ballistic
open Lean.Grind Std
variable {R:Type}[Field R]
def H(b:R)(f:Int→R)(n:Int):R:=b*(f (n+1)+f (n-1))
def V(b:R)(f:Int→R)(n:Int):R:=b*(f (n+1)-f (n-1))
def X(x:Int→R)(f:Int→R)(n:Int):R:=x n*f n
def half(b:R)(f:Nat→R):Nat→R | 0=>b*f 1 | n+1=>b*(f (n+2)+f n)
def pull(f:Int→R)(n:Nat):R:=f ((n:Int)+1)
theorem born_half(b:R)(f:Int→R)(zero:f 0=0)(n:Nat):pull (H b f) n=half b (pull f) n:=by
 cases n with
 | zero=>change b*(f 2+f 0)=b*f 2;rw [zero,Semiring.add_zero]
 | succ n=>
   have x:(((n+1:Nat):Int)+1)+1=((n+2:Nat):Int)+1:=by omega
   have y:(((n+1:Nat):Int)+1)-1=(n:Int)+1:=by omega
   simp only [pull,H,half,x,y]
theorem odd_invariant(b:R)(f:Int→R)(odd:∀n,f (-n)= -f n)(n:Int):H b f (-n)= -H b f n:=by
 unfold H;rw [show -n+1= -(n-1) by omega,show -n-1= -(n+1) by omega,odd,odd];grind
/-- Exact lattice Heisenberg velocity and zero second commutator. -/
theorem velocity(b:R)(x:Int→R)(f:Int→R)(n:Int)(up:x (n+1)=x n+1)(dn:x (n-1)=x n-1):
 H b (X x f) n-X x (H b f) n=V b f n:=by simp only [X,H,V,up,dn];grind
theorem conserved(b:R)(f:Int→R)(n:Int):H b (V b f) n=V b (H b f) n:=by
 simp only [H,V,show n+1-1=n by omega,show n-1+1=n by omega];grind
def rootOdd(n:Int):R:=if n=1 then 1 else if n= -1 then -1 else 0
theorem root_wave(b:R)(n:Int):V b rootOdd n=if n=0 then 2*b else if n=2 ∨ n= -2 then -b else 0:=by
 by_cases a:n=0
 · subst n;simp [V,rootOdd] <;>grind
 by_cases d:n=2
 · subst n;simp [V,rootOdd] <;>grind
 by_cases e:n= -2
 · subst n;simp [V,rootOdd] <;>grind
 have p:n+1≠1:=by omega
 have q:n+1≠ -1:=by omega
 have u:n-1≠1:=by omega
 have v:n-1≠ -1:=by omega
 simp [V,rootOdd,a,d,e,p,q,u,v] <;>grind
theorem rms(b:R):(V b rootOdd (-2))^2+(V b rootOdd 0)^2+(V b rootOdd 2)^2=6*b^2:=by
 rw [root_wave,root_wave,root_wave];simp <;>grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Actual square-root clock approximation, quadratic rather than pointwise linear. -/
theorem clock_phase(s y e:R)(s0:0≤s)(y0:0≤y)(energy:e=y^2-s^2):
 e-2*s*(y-s)=(y-s)^2 ∧ 0≤e-2*s*(y-s) ∧ s^2*(e-2*s*(y-s))≤e^2:=by
 have c:0≤(y-s)^2:=OrderedRing.sq_nonneg
 have d:=OrderedRing.mul_nonneg y0 s0
 have p:s^2≤(y+s)^2:=by have yy:0≤y^2:=OrderedRing.sq_nonneg;grind
 have q:=OrderedRing.mul_le_mul_of_nonneg_right p c
 subst e
 constructor
 · grind
 · constructor <;>grind
#print axioms born_half
#print axioms conserved
#print axioms rms
#print axioms clock_phase
end LQG.Canonical.LowBlock.Ballistic

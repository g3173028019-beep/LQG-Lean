import Std
/-! A singly occupied local fermion is a Pauli doublet, not a fourth spatial
edge. The spin-j magnetic polynomial coefficients below are the coefficients
of a homogeneous binary form of degree n=2j, extended by zero off 0..n.
For x=m, J+ f(x)=(x+1) f(x+1), J- f(x)=(n-x+1) f(x-1).
The zero extension is stable: the incoming coefficient at -1 or n+1 is zero.
Coordinates live in the scalar ring to keep every shift and bound exact. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [CommRing K]
abbrev V (K:Type):=K→K→K→Bool→K
def sm (a:K) (f:V K):V K:=fun x y z b=>a*f x y z b
def plus (f g:V K):V K:=fun x y z b=>f x y z b+g x y z b
def minus (f g:V K):V K:=fun x y z b=>f x y z b-g x y z b

/-- 2 σ·J_first + I on an arbitrary entangled magnetic tensor.
The last index is the physical one-fermion spin; z is a spectator index. -/
def P (n:K) (f:V K):V K:=fun x y z b=>match b with
 | false=>(1+n-2*x)*f x y z false+2*(n-x+1)*f (x-1) y z true
 | true=>2*(x+1)*f (x+1) y z false+(1-n+2*x)*f x y z true
def R (m:K) (f:V K):V K:=fun x y z b=>match b with
 | false=>(1+m-2*y)*f x y z false+2*(m-y+1)*f x (y-1) z true
 | true=>2*(y+1)*f x (y+1) z false+(1-m+2*y)*f x y z true

theorem p_square (n:K) (f:V K):P n (P n f)=sm ((n+1)^2) f:=by
 funext x y z b
 have a:x-1+1=x:=by grind
 have d:x+1-1=x:=by grind
 cases b <;> dsimp [P,sm] <;> simp only [a,d] <;> grind
theorem r_square (m:K) (f:V K):R m (R m f)=sm ((m+1)^2) f:=by
 funext x y z b
 have a:y-1+1=y:=by grind
 have d:y+1-1=y:=by grind
 cases b <;> dsimp [R,sm] <;> simp only [a,d] <;> grind
theorem p_sm (n a:K) (f:V K):P n (sm a f)=sm a (P n f):=by
 funext x y z b;cases b <;> dsimp [P,sm] <;> grind
theorem r_sm (m a:K) (f:V K):R m (sm a f)=sm a (R m f):=by
 funext x y z b;cases b <;> dsimp [R,sm] <;> grind
theorem p_plus (n:K) (f g:V K):P n (plus f g)=plus (P n f) (P n g):=by
 funext x y z b;cases b <;> dsimp [P,plus] <;> grind
theorem r_plus (m:K) (f g:V K):R m (plus f g)=plus (R m f) (R m g):=by
 funext x y z b;cases b <;> dsimp [R,plus] <;> grind
theorem p_minus (n:K) (f g:V K):P n (minus f g)=minus (P n f) (P n g):=by
 funext x y z b;cases b <;> dsimp [P,minus] <;> grind
theorem r_minus (m:K) (f g:V K):R m (minus f g)=minus (R m f) (R m g):=by
 funext x y z b;cases b <;> dsimp [R,minus] <;> grind

def anti (n m:K) (f:V K):V K:=plus (P n (R m f)) (R m (P n f))
def comm (n m:K) (f:V K):V K:=minus (P n (R m f)) (R m (P n f))
theorem anti_sm (n m a:K) (f:V K):anti n m (sm a f)=sm a (anti n m f):=by
 unfold anti;rw [r_sm,p_sm,p_sm,r_sm];funext x y z b;dsimp [sm,plus];grind

/-- The noncommuting part squared. This is on the full magnetic tensor
space, before Gauss projection. -/
theorem comm_square (n m:K) (f:V K):
  comm n m (comm n m f)=minus (anti n m (anti n m f)) (sm (4*(n+1)^2*(m+1)^2) f):=by
 unfold comm anti
 simp only [r_minus,p_minus,r_plus,p_plus,r_square,p_square,p_sm,r_sm]
 funext x y z b;dsimp only [minus,plus,sm];grind
#print axioms comm_square
end LQG.Kinematics.Matter.Trivalent

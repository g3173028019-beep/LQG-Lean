import Std
namespace LQG.Canonical.QRLGTT
open Lean.Grind Std
inductive Ax where | x | y | z deriving DecidableEq
open Ax
variable {R:Type}[Field R]
def S(f:Ax→R):R:=f x+f y+f z
def E(d:Ax→R)(a i b:Ax):R:=if a=x ∧ i=b then d b else 0
/-- Products in (3.30) proportional to a longitudinal flux difference vanish separately. -/
theorem killed(d:Ax→R)(long:d x=0)(a b c:Ax):
 E d a c a*E d b c b=0 ∧ E d a c b*E d b c a=0 ∧ E d a a c*E d c b b=0 ∧ E d c a c*E d a b b=0 ∧ E d c a b*E d a b c=0 ∧ E d a b c*E d b a c=0:=by
 cases a <;>cases b <;>cases c <;>simp [E,long] <;>grind
/-- Eight times the remaining curvature after direct substitution, r,s=f±/f; ir,is their inverses. -/
def raw8(r s ir is':R):R:=let a:=r-s;let b:=ir-is';16*(r+s+ir+is'-4)+10*a*b-(a^2+b^2)-2*(a+b)^2
theorem stencil(r s ir is':R):raw8 r s ir is'=16*(r+s+ir+is'-4)-3*(r-s-ir+is')^2:=by unfold raw8;grind
/-- Twice the coefficient of the squared log-profile amplitude. -/
def quad2(a b:R):R:=4*(a^2+b^2)-3*(a-b)^2
theorem smooth(v:R):quad2 v (-v)= -4*v^2:=by unfold quad2;grind
theorem fourier(c s:R)(circle:c^2+s^2=1):8*(1-c)-6*s^2=2*(1-c)*(1-3*c):=by grind
theorem checker:raw8 (2:Rat) 2 (1/2) (1/2)=16 ∧ raw8 (1/2:Rat) (1/2) 2 2=16:=by decide +kernel
/-- Direct Christoffel and Ricci contraction in determinant-one proper distance gauge. -/
def conn(Y Z A B:R):Ax→Ax→Ax→R
 | .x,.y,.y=>Y | .x,.z,.z=>Z | .y,.x,.y=>A | .y,.y,.x=>A | .z,.x,.z=>B | .z,.z,.x=>B | _,_,_=>0
def ric(g:Ax→Ax→Ax→R)(dg:Ax→Ax→Ax→Ax→R)(i:Ax):R:=S fun k=>dg k k i i-dg i k i k+ S (fun j=>g k k j*g j i i-g k i j*g j i k)
theorem components(Y Z v w:R):let g:=conn (v*Y) (-v*Z) (-v) v;let dg:=fun a=>if a=x then conn ((w-2*v^2)*Y) (-(w+2*v^2)*Z) (-w) w else fun _ _ _=>0;ric g dg x= -2*v^2 ∧ ric g dg y=Y*w ∧ ric g dg z= -Z*w:=by
 dsimp [ric,S,conn];constructor;grind;constructor <;>grind
#print axioms killed
#print axioms stencil
#print axioms components
end LQG.Canonical.QRLGTT

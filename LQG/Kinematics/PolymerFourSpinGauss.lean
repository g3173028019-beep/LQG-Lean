import LQG.Kinematics.MatterDoubletFrames
/-! Exact magnetic Gauss space of four gravitational j=1/2 half-edges.
No coordinate basis is assumed orthogonal; the two eps-eps tensors
are obtained by solving the actual generators on all sixteen magnetic components. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four
open Lean.Grind Matter
variable {C:Type} [CommRing C]
abbrev Ket (C:Type):=Bool→Bool→Bool→Bool→C
def epsB : Bool→Bool→C
 | false,true=>1 | true,false=> -1 | _,_=>0
def A (a b c d:Bool):C:=epsB a b*epsB c d
def B (a b c d:Bool):C:=epsB a c*epsB b d
def ket (u v:C)(a b c d:Bool):C:=u*A a b c d+v*B a b c d
def signB (b:Bool):C:=if b then -1 else 1
def cartan (f:Ket C)(a b c d:Bool):C:=(signB a+signB b+signB c+signB d)*f a b c d
def plus (f:Ket C)(a b c d:Bool):C:=
 (if a then 0 else f true b c d)+(if b then 0 else f a true c d)+
 (if c then 0 else f a b true d)+(if d then 0 else f a b c true)
def minus (f:Ket C)(a b c d:Bool):C:=
 (if a then f false b c d else 0)+(if b then f a false c d else 0)+
 (if c then f a b false d else 0)+(if d then f a b c false else 0)
def Gauss (f:Ket C):Prop:=∀a b c d,cartan f a b c d=0 ∧ plus f a b c d=0 ∧ minus f a b c d=0
theorem gauss_ket (u v:C):Gauss (ket u v):=by
 intro a b c d;cases a <;> cases b <;> cases c <;> cases d <;>
 dsimp [cartan,plus,minus,signB,ket,A,B,epsB] <;> grind
theorem two_kill (s:Scalars C)(x:C)(h:2*x=0):x=0:=s.twice x (by grind)
theorem four_kill (s:Scalars C)(x:C)(h:4*x=0):x=0:=by
 apply two_kill s;apply two_kill s;grind
/-- The four one-down output components of J_+ remove four independent
directions in the weight-zero space (six coefficients). -/
theorem solve_level (s:Scalars C)(p q r t u v:C)
 (a:p+q+r=0)(b:p+t+u=0)(c:q+t+v=0)(d:r+u+v=0):
 r= -p-q ∧ t= -p-q ∧ u=q ∧ v=p:=by
 have ht:=two_kill s (t+p+q) (by grind)
 grind
theorem recover (s:Scalars C)(f:Ket C)(h:Gauss f):
 f=ket (f true false true false) (f true true false false):=by
 have z (a b c d:Bool):= (h a b c d).1
 have e1:=(h true false false false).2.1
 have e2:=(h false true false false).2.1
 have e3:=(h false false true false).2.1
 have e4:=(h false false false true).2.1
 dsimp [plus] at e1 e2 e3 e4
 have hv:=solve_level s (f true true false false) (f true false true false) (f true false false true)
   (f false true true false) (f false true false true) (f false false true true)
   (by grind) (by grind) (by grind) (by grind)
 funext a b c d;have h0:=z a b c d
 have t2:=two_kill s (f a b c d);have t4:=four_kill s (f a b c d)
 cases a <;> cases b <;> cases c <;> cases d <;> dsimp [cartan,signB] at h0 <;>
 dsimp [ket,A,B,epsB] <;> grind
theorem independent (u v x y:C)(e:ket u v=ket x y):u=x ∧ v=y:=by
 have h1:=congrFun (congrFun (congrFun (congrFun e true) false) true) false
 have h2:=congrFun (congrFun (congrFun (congrFun e true) true) false) false
 dsimp [ket,A,B,epsB] at h1 h2;grind
#print axioms gauss_ket
#print axioms recover
#print axioms independent
end LQG.Kinematics.Polymer.Bond.Dressed.Four

import LQG.Kinematics.ALTorusCentralHolonomy
/-! The first nontrivial charged sections transverse to torus flatness.
a,b are the real parts of the based handle lifts; c is the scalar
product of their imaginary parts. Although a,b,c individually do not
descend through SO(3) changes of lift, a u, b v, c(u×v) DO descend.
Their genuine squared norms and mutual products yield the transverse
magnetic Gram, including the mixed cubic term a b c. -/
namespace LQG.Kinematics.TorusFlat.Jets
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def w (u v:Q R):V R:=u.v.cross v.v
def c (u v:Q R):R:=u.v.dot v.v
def jx (u:Q R):V R:=V.scale u.s u.v
def jy (v:Q R):V R:=V.scale v.s v.v
def jz (u v:Q R):V R:=V.scale (c u v) (w u v)
def dual (u v:Q R):V R:=u.v.cross (w u v)
theorem central_error (g h:Spin R):
 2+(word g h).tr=4*(g.val.s^2+h.val.s^2-g.val.s^2*h.val.s^2+(c g.val h.val)^2):=by
 rw [trace_defect];have a:=g.property;have b:=h.property
 have u:=V.cross_gram g.val.v h.val.v g.val.v h.val.v
 have s:=V.dot_comm h.val.v g.val.v
 change _=_ at u
 dsimp only [Q.norm] at a b
 dsimp only [size,c];grind
theorem raw_gram (u v:Q R):
 (jx u).dot (jx u)=u.s^2*(u.v.dot u.v) ∧
 (jy v).dot (jy v)=v.s^2*(v.v.dot v.v) ∧
 (jz u v).dot (jz u v)=(c u v)^2*((w u v).dot (w u v)) ∧
 (jx u).dot (jy v)=u.s*v.s*c u v ∧
 (jx u).dot (jz u v)=0 ∧ (jy v).dot (jz u v)=0:=by
 dsimp [jx,jy,jz,w,c,V.dot,V.scale,V.cross]
 repeat' constructor <;>grind
theorem ordinary_gram (u v:Q R):
 (w u v).dot (dual u v)=0 ∧
 (dual u v).dot (dual u v)=(u.v.dot u.v)*((w u v).dot (w u v)):=by
 have a:=V.cross_gram u.v (w u v) u.v (w u v)
 have b:=V.dot_comm (w u v) u.v
 have g:(w u v).dot u.v=0:=by dsimp [w,V.dot,V.cross];grind
 constructor
 · dsimp [w,dual,V.dot,V.cross];grind
 · dsimp only [dual];grind
def sgn (e:Bool):R:=if e then -1 else 1
def lift (e:Bool)(p:Q R):Q R:=⟨sgn e*p.s,V.scale (sgn e) p.v⟩
theorem deck (u v:Q R)(e f:Bool):
 jx (lift e u)=jx u ∧ jy (lift f v)=jy v ∧ jz (lift e u) (lift f v)=jz u v:=by
 cases e <;>cases f <;> refine ⟨?_,?_,?_⟩ <;>apply V.ext <;>
  dsimp [sgn,lift,jx,jy,jz,w,c,V.scale,V.cross,V.dot] <;>grind
/-- Constant adjoint fields on the twisted background have no invariants,
whereas linear fields in the three normal coordinates are exactly
diagonal: every off-diagonal coefficient changes sign under a deck move.
The normal and magnetic frames carry the SAME three distinct characters. -/
def signs (e f:Bool)(x:V R):V R:=⟨sgn e*x.x,sgn f*x.y,(sgn e:R)*(sgn f:R)*x.z⟩
structure M (R:Type) where
 x:V R
 y:V R
 z:V R
def M.act (A:M R)(v:V R):V R:=((V.scale v.x A.x).plus (V.scale v.y A.y)).plus (V.scale v.z A.z)
def equiv (A:M R):Prop:=∀e f:Bool,∀v:V R,A.act (signs e f v)=signs e f (A.act v)
theorem linear_charge (A:M R):equiv A ↔
 A.x.y=0 ∧ A.x.z=0 ∧ A.y.x=0 ∧ A.y.z=0 ∧ A.z.x=0 ∧ A.z.y=0:=by
 constructor
 · intro h
   let X:V R:=⟨1,0,0⟩;let Y:V R:=⟨0,1,0⟩;let Z:V R:=⟨0,0,1⟩
   have a:=congrArg V.y (h true false X)
   have b:=congrArg V.z (h false true X)
   have c:=congrArg V.x (h false true Y)
   have d:=congrArg V.z (h true false Y)
   have e:=congrArg V.x (h false true Z)
   have f:=congrArg V.y (h true false Z)
   dsimp [X,Y,Z,M.act,signs,sgn,V.plus,V.scale] at *
   grind
 · rintro ⟨a,b,c,d,e,f⟩ p q v
   apply V.ext <;>dsimp [M.act,signs,V.plus,V.scale] <;>grind
#print axioms central_error
#print axioms raw_gram
#print axioms ordinary_gram
#print axioms deck
#print axioms linear_charge
end LQG.Kinematics.TorusFlat.Jets

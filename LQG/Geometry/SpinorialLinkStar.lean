import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.SpinorialLinkStar
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]
def sub (a b : V R) : V R := a.plus b.neg
def outer (a b c : V R) : V R := ((b.cross c).plus (c.cross a)).plus (a.cross b)
theorem starTensor (a b c m p q : V R) :
 (sub c b).dot p*((m.cross a).dot q)+(sub a c).dot p*((m.cross b).dot q)+(sub b a).dot p*((m.cross c).dot q)=
 m.dot p*((outer a b c).dot q)-m.dot (outer a b c)*(p.dot q) := by
 dsimp [sub,outer,V.plus,V.neg,V.dot,V.cross]; grind
theorem faceMoment (a b c : V R) : (outer a b c).dot ((a.plus b).plus c)=3*V.vol a b c := by
 dsimp [outer,V.plus,V.dot,V.cross,V.vol]; grind
theorem polygonTerm (u v r s : R) : (u+v)*(s-r)=u*s-v*r+(v*s-u*r) := by grind
def imag (p : V R) : Q R := ⟨0,p⟩
def qadd (p q : Q R) : Q R := ⟨p.s+q.s,p.v.plus q.v⟩
def term (k b : V R) (x : Q R) : Q R := ((imag k).prod x).prod (imag b)
def pulse (a b c : V R) (x : Q R) : Q R := qadd (qadd (term ⟨1,0,0⟩ a x) (term ⟨0,1,0⟩ b x)) (term ⟨0,0,1⟩ c x)
theorem fullCurvature (a b c p q : V R) :
 2*((⟨a.dot p,b.dot p,c.dot p⟩ : V R).dot q)+(pulse a b c Q.eye).s*(p.dot q)+((pulse a b c (imag p)).v.dot q)+(((pulse a b c Q.eye).v.cross p).dot q)=0 := by
 dsimp [pulse,term,imag,qadd,Q.eye,Q.prod,V.zero,V.plus,V.scale,V.cross,V.dot]; grind
#print axioms starTensor
#print axioms fullCurvature
end LQG.Geometry.SpinorialLinkStar

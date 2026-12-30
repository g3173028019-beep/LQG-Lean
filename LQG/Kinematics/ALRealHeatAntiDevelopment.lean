import LQG.Kinematics.WilsonGraphFrame
/-! Anti-developing actual projective SU(2) heat increments, without
identifying their quaternion vectors with independent Gaussians at
finite resolution. The ordered product has a nonzero area cross term;
the genuine character fourth moment bounds the missing small cells. -/
namespace LQG.Kinematics.RealHeatDifferentials
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def delta (u:Q R):V R:=V.scale 2 u.v
def ssub (a b:V R):V R:=a.plus b.neg
theorem finite_development_error (p q:Q R):
 ssub (delta (p.prod q)) ((delta p).plus (delta q))=
 ((V.scale (q.s-1) (delta p)).plus (V.scale (p.s-1) (delta q))).plus
       (V.scale 2 (p.v.cross q.v)):=by
 apply V.ext <;>dsimp [ssub,delta,Q.prod,V.plus,V.scale,V.neg,V.cross]<;>grind
def spinOneChar (c:R):R:=4*c^2-1
def spinTwoChar (c:R):R:=16*c^4-12*c^2+1
theorem true_fourth (g:Spin R):
 ((delta g.val).dot (delta g.val))^2=
 10-5*spinOneChar g.val.s+spinTwoChar g.val.s:=by
 have u:=g.property
 dsimp [Q.norm] at u
 have h:(delta g.val).dot (delta g.val)=4*(g.val.v.dot g.val.v):=by
   dsimp [delta,V.dot,V.scale];grind
 rw [h];dsimp [spinOneChar,spinTwoChar];grind
theorem heat_fourth (p:R):10-5*(3*p)+5*p^3=5*(1-p)^2*(2+p):=by grind
def chord2 (p q:Q R):R:=(p.s-q.s)^2+(ssub p.v q.v).dot (ssub p.v q.v)
theorem unit_product_error (p q:Spin R):chord2 p.val q.val=
   2*(1-(p.val.prod q.val.bar).s):=by
 have hp:=p.property;have hq:=q.property
 dsimp [chord2,ssub,Q.norm,Q.prod,Q.bar,V.dot,V.neg,V.plus] at *;grind
/-- Measured loss on concatenating two cells with central mean
overlaps u and v. The correction is not a triangle-norm bound. -/
theorem overlap_concat (u v:R):
 2*(1-u*v)=2*(1-u)+2*u*(1-v):=by grind
#print axioms finite_development_error
#print axioms true_fourth
#print axioms unit_product_error
end LQG.Kinematics.RealHeatDifferentials


import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.MatterGraspTransport
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
def ei :Q R:=⟨0,⟨1,0,0⟩⟩
def ej :Q R:=⟨0,⟨0,1,0⟩⟩
def ek :Q R:=⟨0,⟨0,0,1⟩⟩
def add (a b:Q R):Q R:=⟨a.s+b.s,a.v.plus b.v⟩
def grasp (b u:Q R):Q R:=(b.prod u).prod b
def bare (u:Q R):Q R:=add (add (grasp ei u) (grasp ej u)) (grasp ek u)
theorem undressed (u:Q R):bare u=⟨-(3*u.s),u.v⟩:=by
 apply Q.ext <;> dsimp [bare,grasp,ei,ej,ek,add,Q.prod,V.plus,V.scale,V.dot,V.cross] <;> grind
theorem overlap (u:Q R):(u.bar.prod (bare u)).s= -(3*u.s*u.s)+u.v.dot u.v:=by
 rw [undressed];dsimp [Q.bar,Q.prod,V.dot,V.neg];grind
theorem right_one (p:Q R):p.prod Q.eye=p:=by
 apply Q.ext <;> dsimp [Q.eye,Q.prod,V.plus,V.scale,V.dot,V.cross,V.zero] <;> grind
theorem dressed (u b:Q R)(hu:u.norm=1):((((u.prod b).prod u.bar).prod u).prod b)=u.prod (b.prod b):=by
 rw [Q.prod_assoc (u.prod b) u.bar u,Q.bar_mul u hu,right_one,Q.prod_assoc]
theorem affine_gram (s x y z:R):
 (1+s*s)*x^2+(s*x+y)^2+z^2-2*s*x*(s*x+y)=x^2+y^2+z^2:=by grind
#print axioms undressed
#print axioms dressed
end LQG.Geometry.MatterGraspTransport

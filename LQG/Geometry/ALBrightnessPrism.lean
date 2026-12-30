import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.ALBrightnessPrism
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def top (t:R):V R:=⟨0,0,1+t⟩
def a : V R:=⟨0,-2,0⟩
def b (t:R):V R:=⟨2,2*(1-t),0⟩
def c (t:R):V R:=⟨0,2*t,0⟩
def d : V R:=⟨-2,0,0⟩
def det (t:R) (u v:V R):R:=dot (top t) (cross u v)
def cubic (t:R):R:=2*(det t a (b t)-det t a d+det t (b t) (c t)+det t (b t) d+det t (c t) d)
theorem prism (t:R):plus (plus a (b t)) (plus (c t) d)=⟨0,0,0⟩ ∧ cubic t=8*(1+t)*(3+t):=by
 simp only [plus,a,b,c,d,cubic,det,top,dot,cross,V.mk.injEq];grind
theorem same_cell : 52*19-172*5=(128:Nat) ∧ 44^2+117^2=(125:Nat)^2 ∧ 44^2+240^2=(244:Nat)^2 ∧ 117^2+240^2=(267:Nat)^2:=by decide
#print axioms prism
#print axioms same_cell
end LQG.Geometry.ALBrightnessPrism

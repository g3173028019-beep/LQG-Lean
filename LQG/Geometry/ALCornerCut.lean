import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.ALCornerCut
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def F (u:R):Nat→V R
 | 0=>⟨1,1,1⟩ | 1=>⟨-u,-u,-u⟩ | 2=>⟨1-u,u-1,u-1⟩ | 3=>⟨u-1,1-u,u-1⟩ | _=>⟨u-1,u-1,1-u⟩
def q (u:R) (i j k:Nat):R:=dot (F u i) (cross (F u j) (F u k))
def grasp (u a b c d e f g:R):R:=a*q u 0 2 3+b*q u 0 3 4+c*q u 0 4 2+d*q u 1 2 3+e*q u 1 3 4+f*q u 1 4 2+g*q u 2 3 4
theorem all_signs (u a b c d e f g:R):grasp u a b c d e f g=4*(1-u)^2*((a+b+c-g)+(g-d-e-f)*u) ∧ q u 0 1 2=0:=by
 simp only [grasp,q,F,dot,cross];grind
theorem no_two:(List.range 20).all (fun i=>(List.range 40).all (fun j=>1521*(i+1) != 784*(j+1)))=true:=by decide
theorem endpoint_gap:(List.range 4).all (fun i=>(List.range 6).all (fun j=>let a:=9*(i+1);let b:=4*(j+1);decide (a+b≤19*((a-b)+(b-a)))))=true:=by decide
#print axioms all_signs
#print axioms no_two
#print axioms endpoint_gap
end LQG.Geometry.ALCornerCut

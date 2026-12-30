import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.IntertwinerWeylKernel
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def fourth (a b c:V R):V R:=times (-1) (plus a (plus b c))
theorem wedge (a b c:V R):cross (cross a b) (cross c (fourth a b c))=times (dot a (cross b c)) (plus a b):=by
 simp only [cross,dot,fourth,times,plus,V.mk.injEq];grind
theorem coslaw (u v:V R):norm (cross u v)+(dot u v)^2=norm u*norm v:=by
 simp only [norm,cross,dot];grind
theorem face_heron (a b p d:R) (h:p^2=a^2+b^2+2*d):4*(a^2*b^2-d^2)=((a+b)^2-p^2)*(p^2-(a-b)^2):=by rw [h];grind
abbrev W (I R:Type):=I→R
def addW {I:Type} (x y:W I R):W I R:=fun i=>x i+y i
theorem cut {I:Type} (r u w:W I R→W I R) (ar:∀x y,r (addW x y)=addW (r x) (r y)) (aw:∀x y,w (addW x y)=addW (w x) (w y)) (x:W I R):let v:=w (addW (r x) (u x)); addW (r v) (u v)=addW (r (w (r x))) (addW (r (w (u x))) (u v)):=by
 dsimp only;rw [aw,ar];funext i;simp only [addW];grind
#print axioms wedge
#print axioms coslaw
#print axioms face_heron
#print axioms cut
end LQG.Geometry.IntertwinerWeylKernel

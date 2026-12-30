import Std
/-! Exact tangle action on the two overlapping link patterns in the
three fundamental charge-one block (or four punctures fusing to zero).
Gram is not the identity in this basis. Coherent order of genuine
pure braids reads the oriented flux triple. See horizon-braid-flux.md. -/
namespace LQG.Phenomenology.HorizonPureBraidFlux
open Std Lean.Grind
variable {R:Type} [CommRing R]
def p (t:R)(v:R×R):R×R := (v.1+t*v.2,0)
def q (t:R)(v:R×R):R×R := (0,t*v.1+v.2)
def sc (c:R)(v:R×R):R×R := (c*v.1,c*v.2)
def sub (v w:R×R):R×R := (v.1-w.1,v.2-w.2)
def plus (v w:R×R):R×R := (v.1+w.1,v.2+w.2)
def ab (t:R)(v:R×R):R×R := sub (p t (q t v)) (q t (p t v))
def gram (t:R)(v w:R×R):R := v.1*w.1+v.2*w.2+t*(v.1*w.2+v.2*w.1)
def a (t s:R)(v:R×R):R×R := plus v (sc s (p t v))
def b (t s:R)(v:R×R):R×R := plus v (sc s (q t v))
theorem actual_jones_projections (t x y:R):
    p t (q t (p t (x,y)))=sc (t^2) (p t (x,y)) ∧
    q t (p t (q t (x,y)))=sc (t^2) (q t (x,y)):=by
  constructor <;> apply Prod.ext <;> dsimp [p,q,sc] <;> grind
theorem true_braid_defect (t s x y:R):
    sub (a t s (b t s (a t s (x,y)))) (b t s (a t s (b t s (x,y))))=
    sc (s*(1+s+t^2*s^2)) (sub (p t (x,y)) (q t (x,y))):=by
  apply Prod.ext <;> dsimp [a,b,plus,sub,sc,p,q] <;> grind
theorem ordered_pure_readout (t s r x y:R):
    sub (a t s (b t r (x,y))) (b t r (a t s (x,y)))=
    sc (s*r) (ab t (x,y)):=by
  apply Prod.ext <;> dsimp [a,b,ab,p,q,plus,sub,sc] <;> grind
theorem chirality_square (t x y:R):
    ab t (ab t (x,y))=sc (-(t^2*(1-t^2))) (x,y):=by
  apply Prod.ext <;> dsimp [ab,sub,p,q,sc] <;> grind
theorem gram_response (t x y z w:R):
    gram t (ab t (x,y)) (z,w)+gram t (x,y) (ab t (z,w))=0 ∧
    gram t (ab t (x,y)) (ab t (z,w))=t^2*(1-t^2)*gram t (x,y) (z,w):=by
  dsimp [gram,ab,sub,p,q];constructor <;> grind
end LQG.Phenomenology.HorizonPureBraidFlux
#print axioms LQG.Phenomenology.HorizonPureBraidFlux.true_braid_defect
#print axioms LQG.Phenomenology.HorizonPureBraidFlux.gram_response

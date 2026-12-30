import Std
namespace LQG.Canonical.ALPlaquetteCurvatureFlux
open Lean.Grind Std
structure Q (R:Type) where
 a:R
 b:R
 c:R
 d:R
variable {R:Type} [Field R]
def m (x y:Q R):Q R:=⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a⟩
def bar (x:Q R):Q R:=⟨x.a,-x.b,-x.c,-x.d⟩
def n2 (x:Q R):R:=x.a^2+x.b^2+x.c^2+x.d^2
def sc (s:R)(x:Q R):Q R:=⟨s*x.a,s*x.b,s*x.c,s*x.d⟩
def face (x y:Q R):Q R:=m x (bar y)
def next (x z:Q R):Q R:=m (bar z) x
theorem reverseEdge (x y:Q R):next x (face x y)=sc (n2 x) y := by
 cases x; cases y; dsimp [next,face,m,bar,sc,n2]; congr 1 <;> grind
theorem reverseFace (x z:Q R):face x (next x z)=sc (n2 x) z := by
 cases x; cases z; dsimp [next,face,m,bar,sc,n2]; congr 1 <;> grind
theorem unitVariance (s:R)(h:s+s+s+s=1):(-2:R)^2*s=1 := by grind
#print axioms reverseEdge
#print axioms reverseFace
end LQG.Canonical.ALPlaquetteCurvatureFlux

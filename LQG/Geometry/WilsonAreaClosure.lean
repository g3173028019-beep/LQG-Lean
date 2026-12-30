import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.WilsonAreaClosure
open Lean.Grind LQG.Geometry.HaarTangentGeometry
open LQG.Geometry.CoherentGaussSupport
variable {R:Type} [CommRing R]
abbrev Q (R:Type):=R×V R
def mult (a b:Q R):Q R:=(a.1*b.1-dot a.2 b.2,minus (plus (times a.1 b.2) (times b.1 a.2)) (cross a.2 b.2))
def rev (a:Q R):Q R:=(a.1,times (-1) a.2)
def tr3 (a b c:Q R):R:=(mult (mult a b) c).1
theorem magnetic (a b:Q R) (z:CSpin R):haarAction a.1 a.2 (haarAction b.1 b.2 z)=haarAction (mult a b).1 (mult a b).2 z:=by
 funext i;cases i <;> apply Prod.ext <;> simp [haarAction,mult,pauli,dot,plus,times,minus,cross,cadd,cmul,cscale] <;> grind
theorem even_pair (a b:Q R):(mult (rev a) (rev b)).1=(mult a b).1:=by simp only [mult,rev,times,dot];grind
theorem mirror3 (a b c:Q R):tr3 a b c-tr3 (rev a) (rev b) (rev c)=2*dot (cross a.2 b.2) c.2:=by simp only [tr3,mult,rev,times,minus,plus,dot,cross];grind
#print axioms magnetic
#print axioms mirror3
end LQG.Geometry.WilsonAreaClosure

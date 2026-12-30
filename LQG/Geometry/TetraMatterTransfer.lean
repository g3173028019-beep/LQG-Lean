import Std
namespace LQG.Geometry.TetraMatterTransfer
open Lean.Grind
structure G (R:Type) where
 a:R
 b:R
 c:R
 p:R
 q:R
 r:R
variable {R:Type} [CommRing R]
def sc (t:R)(g:G R):G R:=⟨t*g.a,t*g.b,t*g.c,t*g.p,t*g.q,t*g.r⟩
def det (g:G R):R:=g.a*g.b*g.c+2*g.p*g.q*g.r-g.a*g.r^2-g.b*g.q^2-g.c*g.p^2
def adj (g:G R):G R:=⟨g.b*g.c-g.r^2,g.a*g.c-g.q^2,g.a*g.b-g.p^2,g.q*g.r-g.p*g.c,g.p*g.r-g.q*g.b,g.p*g.q-g.r*g.a⟩
theorem adj_twice (g:G R):adj (adj g)=sc (det g) g:=by
 cases g;simp only [adj,sc,det];congr 1 <;> grind
theorem adj_sc (g:G R)(t:R):adj (sc t g)=sc (t^2) (adj g):=by
 cases g;simp only [adj,sc];congr 1 <;> grind
theorem combine (x y:R)(g:G R):sc x (sc y g)=sc (x*y) g:=by
 cases g;simp only [sc];congr 1 <;> grind
theorem one (g:G R):sc 1 g=g:=by cases g;simp [sc] <;> grind
theorem recover (g:G R)(d:R)(h:36*d^2*det g=1):sc 36 (adj (sc d (adj g)))=g:=by
 rw [adj_sc,adj_twice,combine,combine,h,one]
theorem bubble (k h z m f e:R):
 (k-z*h)*((k-z*h)*e^2-2*z*m*f*e)=((k-z*h)*e-z*m*f)^2-(z*m*f)^2:=by grind
def mass (a b c d w x y z:R):R:=a*w+b*x+c*y+d*z+(a+b+c+d)*(w+x+y+z)
theorem flip_mass : mass (R:=Int) 1 1 0 0 1 1 0 0 - mass 1 0 0 0 1 0 0 0=4 ∧ mass (R:=Int) 1 1 1 1 1 1 0 0 - mass 1 1 1 1 1 0 0 0=5:=by decide +kernel
#print axioms recover
#print axioms bubble
end LQG.Geometry.TetraMatterTransfer

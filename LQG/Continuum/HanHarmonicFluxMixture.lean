import Init.Grind
/-! Genuine four-winding commutators produce six normal directions
sharing the same spacetime line.  These are not eighteen independent
color/plaquette Gaussian zero modes. -/
namespace LQG.Continuum.HarmonicFlux
open Lean.Grind Std
variable {R:Type}[CommRing R]
structure P (R:Type) where
 a:R
 b:R
 c:R
 d:R
def dot (x y:P R):R:=x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
structure B (R:Type) where
 ab:R
 ac:R
 ad:R
 bc:R
 bd:R
 cd:R
def ext (x y:P R):B R:=⟨x.a*y.b-x.b*y.a,x.a*y.c-x.c*y.a,x.a*y.d-x.d*y.a,
 x.b*y.c-x.c*y.b,x.b*y.d-x.d*y.b,x.c*y.d-x.d*y.c⟩
def square (x:B R):R:=x.ab^2+x.ac^2+x.ad^2+x.bc^2+x.bd^2+x.cd^2
def top (x y:B R):R:=x.ab*y.cd-x.ac*y.bd+x.ad*y.bc+x.bc*y.ad-x.bd*y.ac+x.cd*y.ab
theorem mutual_pontryagin_zero (l v w:P R):top (ext l v) (ext l w)=0:=by
 simp only [top,ext];grind
theorem measured_flux_norm (l v:P R): square (ext l v)=dot l l*dot v v-(dot l v)^2:=by
 simp only [square,ext,dot];grind
/-- The missing three degrees of freedom in the *finite* action
survive the exact/harmonic split, not an isolated area-law number. -/
theorem dimension_split (v:Int):9*(v-1)+6=9*v-3 ∧ 21*v+9*(v-1)+6=30*v-3:=by omega
#print axioms mutual_pontryagin_zero
#print axioms measured_flux_norm
end LQG.Continuum.HarmonicFlux

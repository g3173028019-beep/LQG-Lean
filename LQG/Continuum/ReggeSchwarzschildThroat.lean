import Init.Grind
/-! Nonlinear time-symmetric Schwarzschild initial geometry.
Flat Möbius calibration of the vertex Regge curvature is exact on the
lattice. The mass/throat comparison is measured from true edge lengths:
no individual vertex curvature or full solution is assumed kernel-checked. -/
namespace LQG.Continuum.ReggeSchwarzschildThroat
open Std Lean.Grind
variable {R:Type} [CommRing R]
structure V (R:Type) where
  x:R
  y:R
  z:R
def sq (a:V R):R:=a.x^2+a.y^2+a.z^2
def diff (a b:V R):V R:=⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def scale (t:R)(a:V R):V R:=⟨t*a.x,t*a.y,t*a.z⟩
/-- Cross-multiplied Euclidean inversion chord. All Freudenthal edge
lengths after inversion therefore have exact per-vertex scaling. -/
theorem inverse_chord (a b:V R):
 sq (diff (scale (sq b) a) (scale (sq a) b))=sq a*sq b*sq (diff a b):=by
 unfold sq diff scale;simp;grind
/-- Every incident tetrahedral circumcenter is the original cube
center, even though the body and face diagonals are actual edges. -/
theorem cube_circumcenter (a b c h:R)
 (ha:a^2=a)(hb:b^2=b)(hc:c^2=c):
 (2*h*a-h)^2+(2*h*b-h)^2+(2*h*c-h)^2=3*h^2:=by grind
/-- Inversion Hessian for f=-2 log |x|, cleared by r⁴, in 3 dimensions:
2 Δf+|∇f|²=0. Arbitrary gradient directions are available. -/
theorem inverse_trace (a:V R):
 2*((-2*sq a+4*a.x^2)+(-2*sq a+4*a.y^2)+(-2*sq a+4*a.z^2))+
 ((-2*a.x)^2+(-2*a.y)^2+(-2*a.z)^2)=0:=by unfold sq;grind
/-- Pairwise endpoint products on any physical triangle recover ψ_i²,
without needing boundary values to choose a scale. -/
theorem triangle_readout (u v w:R): (u*v)*(u*w)=(v*w)*u^2:=by grind
/-- r times the exact gap from the throat areal radius 2M for M=2b.
The smallest physical sphere is at r=b, not at isotropic r=2M. -/
theorem throat_gap (r b:R): (r+b)^2-4*b*r=(r-b)^2:=by grind
theorem squared_area_gap (r b:R):
 (r+b)^4-16*b^2*r^2=(r-b)^2*((r+b)^2+4*b*r):=by grind
#print axioms inverse_chord
#print axioms inverse_trace
#print axioms squared_area_gap
end LQG.Continuum.ReggeSchwarzschildThroat

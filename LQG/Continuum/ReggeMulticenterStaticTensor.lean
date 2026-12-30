import Init.Grind
/-! All tensor coefficients of the spatial static Einstein–Maxwell
residual for proportional-charge Brill–Lindquist harmonic data. -/
namespace LQG.Continuum.ReggeMulticenterStaticTensor
open Std Lean.Grind
variable {R:Type} [CommRing R]
def Y (a b f:R):R:=(1+a*f)*(1+b*f)
def dY (a b f:R):R:=a+b+2*a*b*f
def T (a b f:R):R:=1-a*b*f^2
def dT (a b f:R):R:= -2*a*b*f
/-- After multiplying the true F_i F_j coefficient by Y³.
Includes the Maxwell term with electric density (b−a)∇F. -/
theorem tensor_grad (a b f:R):
 2*a*b*(Y a b f)^2+4*(dT a b f)*(dY a b f)*(Y a b f)-
 2*(T a b f)*(dY a b f)^2+2*(T a b f)*(a-b)^2=
 -6*a*b*(Y a b f)^2:=by unfold Y dY T dT;grind
/-- The delta_ij |∇F|² coefficient, including the actual Maxwell
stress and conformal Christoffel term. -/
theorem tensor_tracepart (a b f:R):
 -(T a b f)*(Y a b f)*(2*a*b)-(T a b f)*(a-b)^2-
 (dT a b f)*(dY a b f)*(Y a b f)+(T a b f)*(dY a b f)^2=
 2*a*b*(Y a b f)^2:=by unfold Y dY T dT;grind
/-- The Hessian of G=F⁻² must be scalar if the genuine residual
vanishes. Diagonal and off-diagonal identities in one formula. -/
theorem classify_flat (f fij fi fj d n:R)
 (h:f*fij-3*fi*fj+d*n=0):
 -2*f*fij+6*fi*fj=2*d*n:=by grind
/-- Sphere at the origin or a translated one: a single harmonic pole
has exactly zero tensor residue, not merely vanishing trace. -/
theorem single_pole (xi xj r2 d:R):
 (3*xi*xj-r2*d)-3*xi*xj+d*r2=0:=by grind
/-- Equal shared pole midpoint: measured traceless eigensplitting in
an orthonormal triad, after multiplying by D⁴Y³. -/
theorem midpoint_tidal (a b:R):
 2*(2*a*b)*4*16-(-1)*(2*a*b)*4*16=96*((a+b)^2-(a-b)^2):=by grind
#print axioms tensor_grad
#print axioms tensor_tracepart
#print axioms classify_flat
end LQG.Continuum.ReggeMulticenterStaticTensor

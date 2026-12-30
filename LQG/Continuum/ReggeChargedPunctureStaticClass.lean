import Init.Grind
/-! Full harmonic-pair sector, electrostatic lapse not a priori fixed at
the internal ends. Wronskian means every electric face flux survives
the shear exactly. Tensor separation distinguishes individual poles
and independent pairs. -/
namespace LQG.Continuum.PunctureStaticClass
open Std Lean.Grind
variable {R:Type} [CommRing R]
theorem determinant_flux (a b c d u v du dv:R)(hd:a*d-b*c=1):
 (a*u+b*v)*(c*du+d*dv)-(c*u+d*v)*(a*du+b*dv)=u*dv-v*du:=by grind
/-- The two infinitesimal trace-free shears realize NY=cV²+dU². -/
theorem actual_shear (c d u v:R):
 ((2*c*v)*v+u*(2*d*u))=2*(c*v^2+d*u^2):=by grind
/-- Coefficient of each tensor entry times Y for T=U² in the
electrostatic lapse: Maxwell, Ricci, and Hessian gradient terms cancel
the mixed U,V contributions exactly. The symbols X_i,... are log-gradients. -/
theorem independent_tensor (ui uj vi vj:R):
 -2*ui*uj+4*(ui*(uj+vj)+uj*(ui+vi))-2*(ui+vi)*(uj+vj)+2*(vi-ui)*(vj-uj)=
 6*ui*uj:=by grind
theorem independent_trace (u v:R):
 u^2+v^2-2*u*(u+v)-(v-u)^2= -2*u^2:=by grind
/-- Exact sign averaging isolates the individual and bilinear pole
characters. Empty and odd contributions cannot cancel a pair. -/
def signed (X Y Z W s t:R):R:=W+s*X+t*Y+s*t*Z
theorem projection_pair (X Y Z W:R):
 signed X Y Z W 1 1-signed X Y Z W (-1) 1-signed X Y Z W 1 (-1)+
 signed X Y Z W (-1) (-1)=4*Z:=by unfold signed;grind
theorem projection_first (X Y Z W:R):
 signed X Y Z W 1 1-signed X Y Z W (-1) 1+signed X Y Z W 1 (-1)-
 signed X Y Z W (-1) (-1)=4*X:=by unfold signed;grind
/-- If b>0,a>0, a common ratio and a distinct occupied pair reduce the
coefficient equations to c+d r=c+d r²=0 with c+d=1. They imply r=0:
a positive common ratio cannot describe a genuine static binary. -/
theorem common_ratio (c d r:Rat)(h0:c+d=1)(h1:c+d*r=0)(h2:c+d*r^2=0):
 r=0:=by grind
#print axioms independent_tensor
#print axioms projection_pair
#print axioms common_ratio
end LQG.Continuum.PunctureStaticClass

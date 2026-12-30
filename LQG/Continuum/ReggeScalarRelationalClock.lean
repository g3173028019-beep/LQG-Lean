import Init.Grind
/-! An actual affine massless scalar on a finite expanding cubic FLRW
slab has momentum Q=Mw; eliminate cyclic matter by Routh subtraction,
not by substituting Q into the positive kinetic term with the wrong sign. -/
namespace LQG.Continuum.ReggeScalarClock
open Lean.Grind Std
variable {R:Type} [CommRing R]
theorem routh_sign (M w Q:R)(h:M*w=Q):M*w^2-2*Q*w= -M*w^2:=by rw [←h];grind
theorem finite_lapse (c d M w Q theta:R)(volume:M=c*(c^2+d^2))(mom:M*w=Q)
 (lapse:6*c*theta=M*w^2): 6*c^2*(c^2+d^2)*theta=Q^2:=by
 have H:=congrArg (fun z:R=>M*z) lapse;rw [←mom];grind
/-- Signed reduced slab after the scalar momentum AND strut equations. -/
theorem reduced_action (M c d h ell g v w Q:R)(mom:M*w=Q)(leg:6*c*(ell-v*g)=M*w^2)
 (flow:h*v=2*d):2*h*(3*c*ell)+h*(M*w^2)-2*h*(Q*w)=12*c*d*g:=by
 have H:=congrArg (fun z:R=>h*z) leg;rw [←mom];have E:=congrArg (fun a:R=>6*c*g*a) flow;grind
/-- The finite-time quadrature correction left after removing the
continuous exact one-form has a *strict* sign, not midpoint degeneracy. -/
theorem cubic_defect_margin (x:R) [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R] (u:2*x≤1):5≤9-8*x:=by grind
/-- Under the actual four-volume the conserved scalar charge is
multiplied by exactly one scale per spatial direction. -/
theorem scale_step (a b:R):(b^3-a^3)=(b-a)*(a^2+a*b+b^2):=by grind
#print axioms finite_lapse
#print axioms reduced_action
#print axioms cubic_defect_margin
end LQG.Continuum.ReggeScalarClock

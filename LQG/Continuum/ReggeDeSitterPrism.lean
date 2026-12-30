import Init.Grind
/-! Positive-Lambda, spatially flat isotropic Lorentzian prisms.
The exact four-volume is not the spatial midpoint cube. Eliminating the
true temporal strut reduces each slab to midpoint quadrature in a². -/
namespace LQG.Continuum.ReggeDeSitter
open Lean.Grind Std
variable {R:Type} [CommRing R]
/-- Four times the mean cross section ∫₀¹(u+(w-u)x)³dx, endpoints c±d. -/
theorem section_mean (c d:R):
 (c-d)^3+(c-d)^2*(c+d)+(c-d)*(c+d)^2+(c+d)^3=4*(c^3+c*d^2):=by grind
/-- Remove the positive middle scale only after substituting the full
endpoint lapse: its argument is the mean of squared endpoint scales. -/
theorem squared_clock (c d:R): (c-d)^2+(c+d)^2=2*(c^2+d^2):=by grind
/-- Once the exact strut constraint is used, the actual reduced action
is 3/2 times the difference of endpoint squares times the velocity
Legendre derivative; no use of a sampled continuum action. -/
theorem reduced_action (c d h v ell g pot:R)
 (elapsed:h*v=2*d)(lapse:3*c*(ell-v*g)=pot):
 2*h*(3*c*ell-pot)=3*((c+d)^2-(c-d)^2)*g:=by
 rw [←lapse];have H:=congrArg (fun z:R=>6*c*g*z) elapsed;grind
/-- Recover the projected circular hinge curvature using θr=4n²A.
The exact finite-time correction to the spatial readout is 1+d²/c². -/
theorem circular_lapse (c d ll n2 A r k:R)
 (h:12*n2*A=ll*(c^2+d^2)*r)(j:k*c^2=4*n2*r*A):
 3*k*c^2=ll*(c^2+d^2)*r^2:=by
 have H:=congrArg (fun z:R=>z*r) h;grind
/-- Exact integrated cross section for unequal axis endpoints: useful
because the three individual spatial variations must also match. -/
theorem triaxial_section (x y z a b c:R):
 (x-a)*(y-b)*(z-c)+(x+a)*(y+b)*(z+c)=
 2*(x*y*z+x*b*c+y*a*c+z*a*b):=by grind
#print axioms section_mean
#print axioms reduced_action
#print axioms circular_lapse
end LQG.Continuum.ReggeDeSitter

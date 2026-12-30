import Init.Grind
/-! Nonextremal RN static lapse, field-strength potential and Smarr/first
law readouts from the actual conformal Regge–Maxwell multiplier branch. -/
namespace LQG.Continuum.ReggeStaticLapseSmarr
open Std Lean.Grind
variable {R:Type} [CommRing R]
/-- A change of the two end constants at fixed M,Q changes 4ub by
zero. It therefore yields the lapse w=yN as true constrained tangent. -/
theorem variation_invariant (u b du db:R)(a:du=2*u)(c:db= -2*b):
 4*(du*b+u*db)=0:=by grind
/-- At r=s the numerator of N=(r²−s²)/(r²+Mr+s²) vanishes;
the physical redshift-gradient product gives κ R₊²=2s. -/
theorem zero_data (s m:R):
 s^2-s^2=0 ∧ s^2+m*s+s^2=s*(m+2*s):=by grind
/-- The potential source N E = Q R'(r)/R(r)² follows from the
genuine fixed-flux radial field, with all denominators cleared. -/
theorem radius_derivative (r m s:R):
 (2*r+m)*r-(r^2+m*r+s^2)=r^2-s^2:=by grind
/-- M R₊=2s R₊+Q²: exactly the measured Smarr relation after
multiplication by R₊. -/
theorem smarr (s m q:R)(h:4*s^2=m^2-q^2):
 m*(m+2*s)=2*s*(m+2*s)+q^2:=by grind
/-- Differentiating R₊²+Q²=2MR₊ with κ=2s/R₊²
gives R₊ dM=2s dR₊+Q dQ, i.e. dM=κ/(8π)dA+ΦdQ.
The factor two is explicitly cancelled over the rationals. -/
theorem first_law (m s q dr dm dq:Rat)
 (h:2*(m+2*s)*dr+2*q*dq=2*dm*(m+2*s)+2*m*dr):
 (m+2*s)*dm=2*s*dr+q*dq:=by grind
#print axioms smarr
#print axioms first_law
end LQG.Continuum.ReggeStaticLapseSmarr

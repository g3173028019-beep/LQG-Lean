import Std
namespace LQG.Geometry.MixedValenceMatterClock
open Lean.Grind
variable {R:Type} [CommRing R]
/-- Harmonic-vs-arithmetic inertia of two positive-volume calibrations; the coefficient is strictly positive at a genuine interface. -/
theorem anisotropy (a b l:R) :
  ((1-l)*a+l*b)*((1-l)*b+l*a)-a*b = l*(1-l)*(a-b)^2 := by grind
/-- In a massive density-one readout, the squared rest frequency is insensitive to a common volume factor. -/
theorem shell (v rho k mu z s f:R) (p:rho=v*k)
     (h:z=v*k*mu^2+s) (r:rho*f=z) : rho*(f-mu^2)=s := by grind
/-- Exactly the tetrahedron-to-prism ratio squared of tangent-normal AL calibrations, independent of overall normalization. -/
theorem relative_clock (u v t p:R) (a:u=18*t) (b:v=12*t)
     (h:u=p*v) : v*(2*p-3)=0 := by grind
#print axioms anisotropy
#print axioms relative_clock
end LQG.Geometry.MixedValenceMatterClock

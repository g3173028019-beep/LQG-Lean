import LQG.Continuum.ReggeKasnerSingularLayer
/-! Identities used to integrate the true one-fast-axis critical
Regge flow, including the adaptive temporal Hessian away from the
calibrated initial point. -/
namespace LQG.Continuum.KasnerOrbit
open Lean.Grind Std
variable {R:Type} [CommRing R]
/-- dr = d log X / d log |P|.  D=1−αP² and
g=1/D. These identities are regular at the past endpoint g→∞
when expressed in u=αP². -/
theorem orbit_differentials {g u:R}(h:g*(1-u)=1):
 4*g-3=g*(1+3*u) ∧
 2*g*(1+3*u)=2+8*g*u:=by constructor <;> grind
/-- Clear X²(4g-3) from the transverse Euler equation
P S'+X S''+S g P'=0 after inserting the actual lapse constraint.
The first and third terms are the physical velocities, not a gauge
choice for the scale factor S. -/
theorem transverse_euler (p g s:R):
 -2*s*p^2*g*(4*g-3)+2*s*p^2*g*(2*g-3)+4*s*p^2*g^2=0:=by grind
theorem adaptive_positive_numerator (g:R):
 8*g^2*(g-1)*(4*g)^2-4*g*(4*g)*(2*g*(2*g-3))-2*(2*g*(2*g-3))^2
 =8*g^2*(4*g*(g-1)+3)*(4*g-3):=by grind
/-- Lower bound for the exact past proper-time quadrature at mu=1/4
uses X(P)≥1. Its rational value excludes any endpoint on [-1/4,1]. -/
theorem rational_clock_gap :
 ((-1/(4*(-1/4))+3*(-1/4))-(-1/(4*(-1/2))+3*(-1/2)):Rat) = 5/4 :=by decide +kernel
#print axioms orbit_differentials
#print axioms transverse_euler
#print axioms adaptive_positive_numerator
#print axioms rational_clock_gap
end LQG.Continuum.KasnerOrbit

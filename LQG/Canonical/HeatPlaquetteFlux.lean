import Std
namespace LQG.Canonical.HeatPlaquetteFlux
open Lean.Grind Std
variable {R:Type} [Field R]
theorem fourthCharacter (z s t m:R)(two:4*s=1+3*z)(four:16*t=2+9*z+5*z^3)(sphere:5*m=16*(1-2*s+t)):5*m=5*(1-z)^2*(2+z) := by grind
theorem varianceDefect (z w a b:R):
 (1-z*w)+(1-z)+(1-w)-2*b*(1-z)-2*a*(1-w)=2*(1-b)*(1-z)+2*(1-a)*(1-w)-(1-z)*(1-w) := by grind
theorem meanStep (a b:R):a*b-1-(a-1)-(b-1)=(a-1)*(b-1) := by grind
theorem heatFourth (z:R):(1-z)^2*(2+z)=2-3*z+z^3 := by grind
#print axioms fourthCharacter
#print axioms varianceDefect
end LQG.Canonical.HeatPlaquetteFlux

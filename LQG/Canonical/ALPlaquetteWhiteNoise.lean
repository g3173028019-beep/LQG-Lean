import Std
namespace LQG.Canonical.ALPlaquetteWhiteNoise
open Lean.Grind Std
variable {R:Type} [Field R]
theorem sphereFourth (m p:R)(norm:4*m+12*p=1)(turn:4*m=2*m+6*p):16*m=2 := by grind
theorem fourthStep (n:R):(3*n^2-n)+6*n+2=3*(n+1)^2-(n+1) := by grind
theorem vectorFourth (a b c:R):2*(a^4+b^4+c^4)+4*(a^2*b^2+a^2*c^2+b^2*c^2)=2*(a^2+b^2+c^2)^2 := by grind
theorem discardedVariance (n k v:R)(h:k*v=n):k*(v^2)=n*v := by
 have hh:=congrArg (fun z:R=>z*v) h; grind
#print axioms sphereFourth
#print axioms fourthStep
end LQG.Canonical.ALPlaquetteWhiteNoise

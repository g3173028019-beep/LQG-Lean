import Std
namespace LQG.Geometry.VolumeSexticDirections
open Lean.Grind
variable {R:Type} [CommRing R]
def response (a b c d t:R):R:=(a+t*(b+t*(c+t*d)))^2
/-- Five configuration commutators remove all but first order. Exact
finite fifth differences show which cofactor entry survives; lower-order
intercept must not be mistaken for a directional derivative. -/
theorem fifth (a b c d t:R):
 response a b c d (t+5)-5*response a b c d (t+4)+10*response a b c d (t+3)
 -10*response a b c d (t+2)+5*response a b c d (t+1)-response a b c d t =
 720*d^2*t+1800*d^2+240*c*d := by
 dsimp [response];grind
/-- Span of nonsingular gradient directions: a common scalar shift can be
cancelled at the level of weak first derivatives. -/
theorem removeShift (x s a b:R) (h:a*(x+s)=b*(x+s)) (hs:a*s=b*s):a*x=b*x := by grind
#print axioms fifth
end LQG.Geometry.VolumeSexticDirections

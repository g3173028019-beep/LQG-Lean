import Std
namespace LQG.Geometry.ReggeInterfaceReflection
open Lean.Grind
variable {R:Type} [CommRing R]
/-- Acoustic reflection on an interface whose face areas really agree, with tangential wave energies u,v. -/
theorem contrast (k l w u v r:R) (a:k^2=w-u) (b:l^2=w-v) (c:r*(k+l)=k-l) :
  r*(k+l)^2=v-u := by grind
/-- Two frequencies of the one-sided complex reflection response recover both transverse symbols. -/
theorem two_frequencies (a b z t u d:R) (hz:a*(z-u)=d) (ht:b*(t-u)=d) :
  (a-b)*u=a*z-b*t ∧ d*(a-b)=a*b*(t-z) := by constructor <;> grind
def tangential (a b c t:R) : R := a+2*b*t+c*t^2
/-- Three independent azimuths suffice for a quadratic tangential form (cleared interpolation). -/
theorem three_directions (a b c p q r s:R) :
  let f:=tangential a b c
  (p-q)*(p-r)*(q-r)*f s =
    (q-r)*f p*(s-q)*(s-r)+(r-p)*f q*(s-p)*(s-r)+(p-q)*f r*(s-p)*(s-q) := by
  dsimp [tangential]; grind
#print axioms contrast
#print axioms three_directions
end LQG.Geometry.ReggeInterfaceReflection

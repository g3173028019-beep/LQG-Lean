import Std
namespace LQG.Geometry.RVAdaptiveMeshWeight
open Lean.Grind
variable {R : Type} [CommRing R]
-- chi=s*f, s=sqrt(D); differentiate twice BEFORE substituting.
theorem halfDensity (s s1 s2 f f1 f2 : R) :
 -s*(s2*f+2*s1*f1+s*f2)+s2*(s*f)= -s*(s*f2+2*s1*f1) := by grind
-- Two positive half widths; denominator-cleared finite-volume weight.
theorem faceRule (area dl dr vl vr w : R)
 (left:vl=2*area*dl) (right:vr=2*area*dr)
 (flux:w*(dl+dr)=area) : w*(vl+vr)=2*area^2 := by
 have t := congrArg (fun z:R => 2*area*z) flux
 grind
-- First-order two-state spectrum in the cosine/sine standing-wave basis.
theorem split (a b k e : R) (lo:a=k*(1-2*e)) (hi:b=k*(1+2*e)) :
 b-a=4*k*e := by grind
#print axioms halfDensity
#print axioms faceRule
end LQG.Geometry.RVAdaptiveMeshWeight

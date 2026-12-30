import Lean

/- Finite algebra in the positive stereographic-force tests of the
   exterior reset cell. No H3 integration is asserted as an axiom. -/
namespace LQG.SpinFoam.TerminalCelestialForce
open Lean.Grind
variable {K : Type} [CommRing K]

/-- If the transverse force vanished, single-line Gauss closure and
    its radial-axis component would impose S=h*c at the unmoved face. -/
theorem missingCharge (S h c : K) (f : S+h=h*(1+c)) : S=h*c := by grind only

/-- Three spatial unit normals, dotted products A,B,C. The squared
    transverse area of the two target directions is the full Gram
    determinant, without inverse physical tetrahedral volume. -/
theorem stereoGram (a b c : K) :
    (1-a^2)*(1-b^2)-(c-a*b)^2=1-a^2-b^2-c^2+2*a*b*c := by grind only

/-- A vector with a component normal to its only possible cancelling
    line retains that oriented area for any coefficient on the line. -/
theorem perpendicularWitness (p q s t a b : K) :
    (a*p+b*s)*t-(a*q+b*t)*s=a*(p*t-q*s) := by grind only

/-- Four independent outward normals: four links to the root plus
    six mutually separated large pairs. Each radius enters the
    kernel exponent four times and the Haar exponent twice. -/
theorem fourFanExponent (a b c d : Int) :
    (a+b+c+d)+(a+b)+(a+c)+(a+d)+(b+c)+(b+d)+(c+d)
      -2*(a+b+c+d)=2*(a+b+c+d) := by omega

theorem fixedExteriorCounts : (4:Nat)*4=16 ∧ 4*6=24 ∧ 2*4-3=5 := by decide

#print axioms missingCharge
#print axioms stereoGram
end LQG.SpinFoam.TerminalCelestialForce

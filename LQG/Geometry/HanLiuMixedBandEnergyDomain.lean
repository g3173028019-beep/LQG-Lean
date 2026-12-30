/- Complete selected finite low-tensor band mixed first coefficient:
   finite weighted Cauchy, shift energy and anti-Hermitian endpoint algebra.
   Infinite Fock and actual source estimates in separate note. -/
namespace LQG.Geometry.HanLiuMixedBandEnergyDomain
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Weighted Cauchy numerator for two incoming shifts, which iterates
    without a number-of-particles loss when each weight is an energy. -/
theorem weightedTwo (w u a b : R) :
    (w+u)*(w*a*a+u*b*b)-(w*a+u*b)^2=w*u*(a-b)^2 := by grind

/-- Three independent shifts; the complete nonnegative pair sum. -/
theorem weightedThree (w u v a b c : R) :
    (w+u+v)*(w*a*a+u*b*b+v*c*c)-(w*a+u*b+v*c)^2 =
      w*u*(a-b)^2+w*v*(a-c)^2+u*v*(b-c)^2 := by grind

/-- A shifted single scalar energy w'≤Cw in a sum with w≤E
    changes the total energy by at most the same uniform factor C≥1.
    The two nonnegative defects are exposed algebraically. -/
theorem shiftedEnergyDefect (C E w w' : R) :
    C*E-(E-w+w')=(C-1)*(E-w)+(C*w-w') := by grind

/-- For one pair of orthogonal complex analysis directions the generator
    with matrix entries z and -conj(z) has zero real quadratic form.
    Coordinates are real and imaginary parts, as is z=(a,b). -/
theorem skewPairRealForm (a b x y u v : R) :
    x*(-a*u-b*v)+y*(-a*v+b*u)+u*(a*x-b*y)+v*(a*y+b*x)=0 := by grind

/-- Raising the particle count by two has exact sum-energy defect equal
    to the energies of the created pair. -/
theorem creationEnergyDefect (E w u : R) :
    (E+w+u)-E=w+u := by grind

#print axioms weightedTwo
#print axioms weightedThree
#print axioms shiftedEnergyDefect
#print axioms skewPairRealForm
#print axioms creationEnergyDefect
end LQG.Geometry.HanLiuMixedBandEnergyDomain

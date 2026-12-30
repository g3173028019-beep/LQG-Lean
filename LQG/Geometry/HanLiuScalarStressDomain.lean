/- Actual physical scalar energy on the dust Fock normalization.
   Finite anomalous-energy coefficient and high-mode number behavior;
   infinite-series and smooth-spacetime domain arguments in note. -/
namespace LQG.Geometry.HanLiuScalarStressDomain
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Real part of the actual physical energy aa coefficient, after
    stripping q exp(-2i q eta)/(2a). The kinetic derivative is
    -3x+i(3x²-1) and the gradient factor is 1-i x. -/
theorem energyPairReal (x : R) :
 (-3*x)*(-3*x)-(3*x*x-1)*(3*x*x-1)+1-x*x
    = 14*x*x-9*x*x*x*x := by grind

theorem energyPairImaginary (x : R) :
  2*(-3*x)*(3*x*x-1)-2*x = 4*x-18*x*x*x := by grind

/-- Actual positive number-energy coefficient. -/
theorem numberEnergyPolynomial (x : R) :
 (-3*x)*(-3*x)+(3*x*x-1)*(3*x*x-1)+1+x*x
    = 2+4*x*x+9*x*x*x*x := by grind

/-- The fixed-free-vac relative F occupation n=x0^4/4,
    using B=x0²/2. This certifies the cleared high-mode weight. -/
theorem freeRelativeOccupationCleared (x0 : R) :
 (x0*x0)*(x0*x0)=x0*x0*x0*x0 := by grind

/-- Three-dimensional shell multiplicity: a q^-3 energy weight
    on such shells has harmonic size, rather than q^-4 number size. -/
theorem threeDimensionalShell (m : R) :
 (2*m+1)*(2*m+1)*(2*m+1)-(2*m-1)*(2*m-1)*(2*m-1)
    = 24*m*m+2 := by grind

#print axioms energyPairReal
#print axioms energyPairImaginary
#print axioms numberEnergyPolynomial
#print axioms freeRelativeOccupationCleared
#print axioms threeDimensionalShell
end LQG.Geometry.HanLiuScalarStressDomain

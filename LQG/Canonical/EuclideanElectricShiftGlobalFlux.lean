import LQG.Canonical.EuclideanElectricShiftFlatRigging
open Std Lean.Grind

/-! Exact finite operator coefficients for the transported global
flux Casimir and fundamental Wilson on the physical class characters.
Original cut graph, Haar group and spectral descent are analytic. -/
namespace LQG.Canonical.EuclideanElectricShiftGlobalFlux

/-- Positive-square normalization of highest spin k=2j. -/
theorem doubledCasimir (j k q : Rat)
    (hk : k=2*j) (hq : q=j*(j+1)) :
    4*q=k*(k+2) := by grind

/-- Wilson insertion raises the spin by one half; the exact
commutator includes the finite 3/4 Casimir offset. -/
theorem upperCasimirDifference (j : Rat) :
    (j+1/2)*(j+3/2)-j*(j+1)=j+3/4 := by grind

/-- The genuine allowed lower spin has the opposite offset. -/
theorem lowerCasimirDifference (j : Rat) :
    (j-1/2)*(j+1/2)-j*(j+1)= -j-1/4 := by grind

/-- The trivial physical character has only the upward term. -/
theorem vacuumWilsonFlux (eta : Rat) :
    eta^2*(1/2*(1/2+1))* (1/2)=3*eta^2/8 := by grind

/-- Nonzero physical collective flux at every nontrivial spin. -/
theorem positiveFlux (eta j : Rat)
    (he : 0<eta) (hj : 0<j) : 0<eta^2*j*(j+1) := by
  have h1 : 0 < j+1 := by grind
  have h2 : 0 < eta*eta := Rat.mul_pos he he
  have h3 : 0 < eta*eta*j := Rat.mul_pos h2 hj
  have h4 : 0 < eta*eta*j*(j+1) := Rat.mul_pos h3 h1
  grind

#print axioms doubledCasimir
#print axioms upperCasimirDifference
#print axioms lowerCasimirDifference
#print axioms vacuumWilsonFlux
#print axioms positiveFlux
end LQG.Canonical.EuclideanElectricShiftGlobalFlux

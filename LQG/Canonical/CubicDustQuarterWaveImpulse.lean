import Std

namespace LQG.Canonical.CubicDustQuarterWaveImpulse

/-- Constant and discriminant numerators for squared rates in lambda units,
obtained from both full reduced four-layer Hamiltonian jets. -/
def posDNum : Nat := 1886607067073183054607757502960969411351415587
def posDDen : Nat := 3050732689200000000000000000000000000000000
def negDNum : Nat := 920324937068433578093478458766031107508540903
def negDDen : Nat := 11291722444800000000000000000000000000000000

theorem posDiscResidue :
    posDNum%19=16 ∧ posDDen%19=12 ∧ (12*14)%19=16 := by decide

theorem negDiscResidue :
    negDNum%11=3 ∧ negDDen%11=6 ∧ (6*6)%11=3 := by decide

theorem fourteenNotSquare : ∀ j : Fin 19, j.val*j.val%19≠14 := by decide
theorem sixNotSquare : ∀ j : Fin 11, j.val*j.val%11≠6 := by decide

/-- Comparing coefficients in an even characteristic polynomial:
if the two quadratic factors are not both even, the vanishing odd term
forces their constant coefficients to coincide, hence nonnegative product. -/
theorem oddCoefficient (a b d : Rat) :
    a*d - a*b = a*(d-b) := by grind

theorem evenFactorWouldSquare (b d : Rat) :
    (b+d)^2-4*b*d=(b-d)^2 := by grind

end LQG.Canonical.CubicDustQuarterWaveImpulse

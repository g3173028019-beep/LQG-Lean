import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustNonflatOriginalLocalPhysicalEnergyGap
section Ring
variable {R : Type} [CommRing R]
/-- The actual signed quadratic has the negative sum of the three vector
squares, not the positive master norm.  At the common-zero point the
differentiation leaves only this squared actual bracket contribution. -/
theorem actualDoubleBracketCoefficient (c d₁ d₂ d₃ : R) :
    2*c^2-2*d₁^2-2*d₂^2-2*d₃^2 = 2*(c^2-(d₁^2+d₂^2+d₃^2)) := by grind

theorem scalarCommutingCoefficient (d₁ d₂ d₃ : R) :
    2*(0^2-(d₁^2+d₂^2+d₃^2)) = -2*(d₁^2+d₂^2+d₃^2) := by grind

/-- Same principal central term on the minus doubled scalar component. -/
theorem doubledSign (a b x : R) : (-a)*(-b)*x = a*b*x := by grind

/-- A finite unitary-word norm telescope plus these square-root form
bounds uses this exact Cauchy difference, without second moments. -/
theorem telescopeCauchy (a b g h : R) :
    (a^2+b^2)*(g^2+h^2)-(a*g+b*h)^2 = (a*h-b*g)^2 := by grind
end Ring
#print axioms actualDoubleBracketCoefficient
#print axioms scalarCommutingCoefficient
#print axioms doubledSign
#print axioms telescopeCauchy
end LQG.Canonical.CubicDustNonflatOriginalLocalPhysicalEnergyGap

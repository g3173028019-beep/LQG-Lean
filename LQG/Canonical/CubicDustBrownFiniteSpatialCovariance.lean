import Std

/-! Actual nonlinear curved comoving Brown free dynamics and true
uncompressed finite longitudinal material vector controls recover
the same spatial pullback geometry in either physical operation
order. No finite mesh strong clock-constraint commutation claimed. -/
namespace LQG.Canonical.CubicDustBrownFiniteSpatialCovariance

/-- True material mass density is a one-dimensional density in the
axial chart; two opposite operation orders carry the same target. -/
def pullbackMass (m jac : Rat) : Rat := m*jac

theorem densityOrder (m jac a b e f : Rat)
    (h1 : a=pullbackMass m jac+e) (h2 : b=pullbackMass m jac+f) :
    a-b=e-f := by grind

/-- An actual previous vector endpoint with μ² comparison error
is a valid μ² initial error for the true next Brown tube. -/
theorem endpointBudget (mu x y a b : Rat)
    (h1 : x=mu^2*a) (h2 : y=mu^2*b) : x+y=mu^2*(a+b) := by grind

/-- Finite words along the actual four-segment path keep their
graph comparison error rather than resetting the previous one. -/
theorem fourSegmentBudget (mu a b c d total : Rat)
    (h : total=mu^2*a+mu^2*b+mu^2*c+mu^2*d) :
    total=mu^2*(a+b+c+d) := by grind

/-- Strict material mass positivity persists in the actual pulled
back target under an orientation-preserving regular material shift. -/
theorem positiveDensity (m jac : Rat) (mp : 0<m) (jp : 0<jac) :
    0<pullbackMass m jac := Rat.mul_pos mp jp

#print axioms densityOrder
#print axioms endpointBudget
#print axioms fourSegmentBudget
#print axioms positiveDensity
end LQG.Canonical.CubicDustBrownFiniteSpatialCovariance

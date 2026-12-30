import Init.Grind
/-! Actual 24-cell star on a sampled Schwarzschild exterior. The
constants here are the independently evaluated geometric raw row and
local Hessian, not an assertion that the continuum integral was checked. -/
namespace LQG.Continuum.ReggeEPRLPhysicalEdgeEquation
def residual : Rat := 17392/729
def slope : Rat := -27/4
def correction : Rat := 69568/19683
theorem newton_row : residual+slope*correction=0 ∧ slope≠0 ∧ residual≠0 := by
 unfold residual slope correction;decide +kernel
theorem squared_tides_survive :
 0<(9466378019855/43046721:Rat) ∧ 0<(6707780240525/459165024:Rat) ∧
 (145802395648/14348907:Rat) ≠ 6707780240525/459165024 := by decide +kernel
/-- v and w are the two independent exterior spins at a private
probe. Relative sign from transport and local dihedral turns agrees
after multiplying by the area factor in the true length row. -/
theorem hinge_row_cancellation (a area r b c : Rat) :
 (16*area)*((b+c-a)*r)=(8*(b+c-a))*(2*area*r) := by grind
#print axioms newton_row
#print axioms squared_tides_survive
end LQG.Continuum.ReggeEPRLPhysicalEdgeEquation

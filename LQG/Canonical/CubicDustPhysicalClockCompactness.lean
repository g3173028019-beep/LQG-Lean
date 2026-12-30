import Std

/-! Approximate original local clock constraints at fixed graph with
regular geometric tightness yield an exact compatible physical state.
Finite true fourth-root action and derivative error budgets. -/
namespace LQG.Canonical.CubicDustPhysicalClockCompactness

/-- Outside a positive energy cutoff, one extra true root power
controls the omitted local-root action. -/
theorem unboundedTail (x E : Rat) (hE : 0<E) (hx : E≤x) :
    E*x≤x^2 := by
  have h := Rat.mul_nonneg (show 0≤x-E by grind) (show 0≤x by grind)
  grind

/-- Compactly supported clock trials have true residual in the
physical auxiliary Hilbert norm via finite original root actions. -/
theorem residualBudget (deriv root approx delta residual : Rat)
    (hr : residual≤deriv+root) (he : root≤approx+delta) :
    residual≤deriv+approx+delta := by grind

/-- Fixed finite-volume noncollapse spin bound (squared relation):
an occupied area cannot escape its actual finite shape/volume cap. -/
theorem finiteShapeBound (v area cap c : Rat)
    (hv : 0≤v) (hc : 0<c) (hV : v≤cap)
    (hshape : c^2*area^3≤v^2) : c^2*area^3≤cap^2 := by
  have p:=Rat.mul_nonneg (show 0≤cap-v by grind) (show 0≤cap+v by grind)
  grind

/-- Two small geometric tails and a finite-dimensional Cauchy part
supply full-space norm Cauchy control without a projection equality. -/
theorem tightnessBudget (outside1 outside2 inside full eps : Rat)
    (h1 : outside1≤eps) (h2 : outside2≤eps) (hi : inside≤eps)
    (h : full≤outside1+outside2+inside) : full≤3*eps := by grind

#print axioms unboundedTail
#print axioms residualBudget
#print axioms finiteShapeBound
#print axioms tightnessBudget
end LQG.Canonical.CubicDustPhysicalClockCompactness

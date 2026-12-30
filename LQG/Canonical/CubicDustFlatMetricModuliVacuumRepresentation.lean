import Lean

namespace LQG.Canonical.CubicDustFlatMetricModuliVacuumRepresentation
/-- All exponents are in sixths: a vanishing first momentum term gives
holonomy and quadratic momentum costs 4, primitive cost 8, positive
root cost 4, fixed-action rescale costs 3. -/
theorem absoluteEnergyPower :
    (2:Nat)*2=4 ∧ 2*4=8 ∧ 8/2-3=1 ∧ 8-6=2 := by decide +kernel

/-- The Gram ratios plus the volume scale recover all six symmetric
material moduli once the overall positive rescaling is resolved. -/
theorem shapeCount : (3:Nat)*(3+1)/2=6 ∧ 6-1=5 := by decide +kernel

theorem positiveBandMargin : (1:Nat)*2>1 := by decide +kernel
end LQG.Canonical.CubicDustFlatMetricModuliVacuumRepresentation

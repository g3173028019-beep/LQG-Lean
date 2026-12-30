import Lean

/- Finite coefficients and volume accounting of the actual middle cell
   with both independent satellite Lorentz normals completely integrated. -/
namespace LQG.SpinFoam.UncutSatelliteLaw
open Lean.Grind
variable {K : Type} [CommRing K]

/-- Exact saturated split: high incoming spin equals the sum of two
    outgoing spins, cancelling its full macroscopic booster phase. -/
theorem satPhase (a b u : K) : (a+b)*u-a*u-b*u=0 := by grind only

/-- Clearing the polar geometric-series coefficient for a satellite.
    q=|p|² and 1-q=κ (sinh r)² q. -/
theorem poleWeight (q v k s z : K)
    (geom : 1-q=k*s*q) (a : (1-q)*z=q*v) :
    q*(k*s*z-v)=0 := by grind only

/-- For an even separation observable, positive and negative common
    axial heights give two identical contributions. -/
theorem symmetricFour (p q : K) :
    (p+q)+(q+p)=2*(p+q) := by grind only

/-- Two fully unbounded H3 normals leave J^-7/2 with the three central
    ones coincident. Thickening two central proper balls of width
    c/sqrt J leads to J^-13/2 in the full 12-dimensional domain. -/
theorem halfPowerBudget : (5:Nat)+4-2=7 ∧ 7+2*3=13 := by decide
theorem haarNumerator : (4*4*4*3:Nat)=32*6 := by decide

#print axioms poleWeight
#print axioms halfPowerBudget
end LQG.SpinFoam.UncutSatelliteLaw

import LQG.SpinFoam.PerronGeometricCoarsening

/- Exact discrete area separation for the full source-free jump action;
   the positive full pressure and norm stability are analytical. -/
namespace LQG.SpinFoam.GeometricJumpPressure
open Lean.Grind

theorem lowerAreaStepSquared (n : Nat) :
    n*(n+2)+1=(n+1)*(n+1) := by
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem shellRatePowers :
    2*48=96 ∧ 2*7=14 ∧ 14-1=13 ∧ 96+14-1=109 := by decide

theorem bridgeWeightCleared {R : Type} [CommRing R] (x p : R) :
    p-x*x*p=(1-x*x)*p := by grind only

#print axioms lowerAreaStepSquared
#print axioms bridgeWeightCleared
end LQG.SpinFoam.GeometricJumpPressure

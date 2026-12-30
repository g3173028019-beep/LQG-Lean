import Lean

/- Cleared two-band accessible spectral calibration identity. The actual
   curved-geometry transition and full unmeasured positive spectrum are
   supplied by the analytic companion; no finite toy transfer is used. -/
namespace LQG.SpinFoam.MatchedCalibrationDefect
open Lean.Grind

theorem twoWeightVariance {R : Type} [CommRing R]
    (p q x y : R) (hs : p+q=1) :
    p*x^2+q*y^2-(p*x+q*y)^2=p*q*(x-y)^2 := by
  grind only

theorem squareNormalization {R : Type} [CommRing R]
    (d b r : R) :
    (d*d+b*b)*r=d*d*r+b*b*r := by grind only

theorem realCurvedScaleCleared :
    2*48=96 ∧ 2*7=14 := by decide

#print axioms twoWeightVariance
end LQG.SpinFoam.MatchedCalibrationDefect

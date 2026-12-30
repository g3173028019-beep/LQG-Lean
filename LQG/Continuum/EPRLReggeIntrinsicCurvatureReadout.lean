import Init.Grind

/-! Exact calibration of the intrinsic two-pair spin meter on the
one-parameter closing tetrahedron of the Lorentzian Regge ball. -/
namespace LQG.Continuum.EPRLReggeIntrinsicCurvatureReadout

def slope (k : Rat) : Rat := 21/32+42*k
def signal (k : Rat) : Rat := (25/21168)*(1-(slope k)^2)

theorem geometryCalibration (k : Rat) :
  1-(21168/25)*signal k=(slope k)^2 := by
  unfold signal
  grind

theorem identifiable (x y : Rat) :
  signal x - signal y =
    (25/504)*(y-x)*(21/16+42*(x+y)) := by
  unfold signal slope
  grind

theorem flatMean : signal 0 = 14575/21676032 := by decide +kernel
theorem markedMean : signal (1/512) = 745375/1387266048 := by decide +kernel
theorem endpointGap : signal 0-signal (1/512)=425/3145728 := by decide +kernel
theorem smallestSlope : (25/504:Rat)*(21/16)=25/384 := by decide +kernel

end LQG.Continuum.EPRLReggeIntrinsicCurvatureReadout

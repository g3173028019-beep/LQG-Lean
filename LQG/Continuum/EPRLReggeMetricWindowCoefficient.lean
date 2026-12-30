import Init.Grind
namespace LQG.Continuum.EPRLReggeMetricWindowCoefficient

/-- Push-forward of a fixed azimuth to the physical area interval. -/
theorem intervalWidth (a b z : Rat) : b*z-a*z=(b-a)*z := by grind

/-- The true squared first outer light spin slope; it is not the metric x_*=1/2. -/
theorem firstSlopeSq : (1+(1/4:Rat)^2)/4=17/64 := by decide +kernel

/-- For the illustrative 10-percent window the metric area actually meets the band
    at a nonzero set of azimuths; the upper area support is not just the metric spin. -/
theorem genuineAcceptance :
    (9/10:Rat)^2*(17/64)<(1/2:Rat)^2 ∧
    (1/2:Rat)^2<(11/10:Rat)^2*(17/64) := by decide +kernel

end LQG.Continuum.EPRLReggeMetricWindowCoefficient

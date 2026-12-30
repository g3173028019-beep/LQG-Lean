import Std

namespace LQG.Canonical.CubicDustMacroscopicClockBudget

/-- Exact change of the homogeneous bounded global area ratio at two
different proper times.  z=exp(-3t), a=exp(-3 delay). -/
theorem ratioStepNumerator (a z : Rat) :
    (4-a*z)*(7-z) - (4-z)*(7-a*z) = 3*z*(1-a) := by grind

/-- Kinematic derivative of A₂/(A₁+A₂) under two distinct ruler rates.
This identity is polynomial after clearing the positive denominator. -/
theorem metricRateNumerator (a b da db : Rat) :
    da * (a+b) - a * (da+db) = da*b-a*db := by grind

/-- The midpoint test costs at most four squared errors at each end. -/
theorem twoEndpointErrors (u v : Rat) (m : Rat)
    (hu : u ≤ m) (hv : v ≤ m) : 4*u+4*v ≤ 8*m := by grind

theorem lateContrast : ((4 : Rat)/49)/4 = 1/49 := by decide +kernel
theorem lateSlope : ((4 : Rat)/7)*(1-4/7) = 12/49 := by decide +kernel
theorem inverseBudget : (3 : Rat)/(8*49) = 3/392 := by decide +kernel

/-- Λ times proper volume has degree one after the simultaneous
curvature/length dilation, just as the curvature constraint. -/
theorem cosmologicalDegree (l v k k' : Rat) (mixed : k'*l*l = k) :
    k'*(l*l*l*v) = l*k*v := by grind

end LQG.Canonical.CubicDustMacroscopicClockBudget

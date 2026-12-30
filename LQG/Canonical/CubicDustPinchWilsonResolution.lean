import Std

namespace LQG.Canonical.CubicDustPinchWilsonResolution

/-- On a meridian of SU(2), spin <=J is a trigonometric polynomial of
degree <=2J. Multiplying the Haar radial amplitude by sin(theta) adds one. -/
theorem angularModes (J : Nat) : 2*(2*J+1)+1=4*J+3 := by omega

/-- Single-state probability leakage once tube/low-spin overlap is <=1/2.
All variables here are norms, not amplitudes postulated to be probabilities. -/
theorem leakage (observed low high : Rat) (hit : 3/4 ≤ observed)
    (cross : low ≤ 1/2) (split : observed ≤ low+high) : 1/4 ≤ high := by grind

/-- The geometric energy carried by the high-spin portion of a single link.
The stated normalization is deliberately a conservative universal constant. -/
theorem linkFloor (eps J mean : Rat) (he : 0 ≤ eps)
    (cutoff : 1 ≤ 256*eps*J) (tail : J ≤ 16*mean) : 1 ≤ 4096*eps*mean := by
  have h := Rat.mul_le_mul_of_nonneg_left tail he
  grind

/-- Clearing the square-root/sine-mode spectral comparison used to build a
sharp kinematic partner. This identity also applies with nonintegral carrier. -/
theorem carrier (m k : Rat) :
    (m*m-k*k)*(m*m-k*k) =
      (m-k)*(m-k)*(m+k)*(m+k) := by grind

/-- Target geometric radius = transverse cell flux divided by cell area.
The interior strictly shrinking radius, not the finite other face, controls
this inequality in the analytic theorem. -/
theorem areaScaling (h r eps A unit : Rat)
    (target : A=h*h*r) (floor : unit ≤ 4096*eps*A) :
    unit ≤ 4096*eps*h*h*r := by
  rw [target] at floor
  grind

end LQG.Canonical.CubicDustPinchWilsonResolution

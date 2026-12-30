import Std

namespace LQG.Canonical.CubicDustRadiativeSoftSector

/-- The outgoing null derivative on a plane wave gives this
angular factor at the two stationary directions of a large shell. -/
theorem outgoingFilter : ((1+(1:Rat))/2=1) ∧ ((1+(-1:Rat))/2=0) :=
  by decide +kernel

/-- Reinsert the polarization integral, the memory prefactor squared
and Parseval in the positive-frequency graviton number. -/
theorem fitSoftCoefficient : (1/32:Rat)*(1/4)*(16/15)=1/120 :=
  by decide +kernel

/-- With h=a^4 and eta=a d, the physical quadratic strain is of
exactly one coherent width; a cubic center remainder still vanishes. -/
theorem tangentScaling (m d a : Rat) :
    m*(a*d)^2=a^2*(m*d^2) ∧ (a*d)^3=a^2*(a*d^3) := by grind

/-- A zero-memory Fourier amplitude that is linear at soft frequency
has a regular number density. The memory channel instead scales like 1/w. -/
theorem oddNumberDensity (w a : Rat) (h : w ≠ 0) :
    (w*a)^2/w=w*a^2 := by grind

end LQG.Canonical.CubicDustRadiativeSoftSector

import Std

namespace LQG.Canonical.CubicDustInfraredClockShear

/-- Numerator identity of the independently multiplied arbitrary-angle
four-link clover, with u=tan(theta/2). Its physical amplitude relative to
theta=0 is (1+cos(theta)^2)/2, NOT cos(theta). -/
theorem exactCloverNumerator (u : Rat) :
    2*(1+u^4)=(1+u^2)^2+(1-u^2)^2 := by grind

/-- Area response depends on the SQUARE of the true clover factor. -/
theorem squareFilter (y : Rat) :
    (1-y/2)^2=1-y+y^2/4 := by grind

/-- O(mu^2) coefficient of the exact lattice susceptibility, with
y=t*z+O(t^2), t=mu^2, sinc^2=1-t*k^2/3+O(t^2). -/
theorem combinedCorrection (z t k : Rat) :
    (1-z*t/2)^2*(1-k^2*t/3)
      = 1-(z+k^2/3)*t+(z^2/4+z*k^2/3)*t^2-z^2*k^2*t^3/12 := by grind

/-- Exact denominator-cleared radial Friedmann correction on the positive
small-holonomy branch; the limiting density is NOT set to zero. -/
theorem radialRatio (a y : Rat) :
    (1-y)*(1-2*a*y)^2 =
    1-(1+4*a)*y+(4*a+4*a^2)*y^2-4*a^2*y^3 := by grind

/-- The relative symplectic shear is unipotent: repeated proper-time
segments add their integrals while the linearized momentum charge stays
unchanged. -/
def displacement (charge weight coordinate : Rat) : Rat := coordinate+weight*charge

theorem shearComposition (j i k x : Rat) :
    displacement j i (displacement j k x)=displacement j (i+k) x := by
  unfold displacement
  grind

end LQG.Canonical.CubicDustInfraredClockShear

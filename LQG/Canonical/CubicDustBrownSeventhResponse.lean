import Std

namespace LQG.Canonical.CubicDustBrownSeventhResponse

/-- Seventh forward difference of a monomial on sites 0,...,7.
The bounded finite-time Heisenberg statistic uses this signed row;
0^0=1 is essential for cancelling constant offsets. -/
def seventh (j : Nat) : Int :=
  (7:Int)^j-7*6^j+21*5^j-35*4^j+35*3^j-21*2^j+7*1^j-0^j

theorem killsLower : ∀ j : Fin 7, seventh j.val=0 := by decide +kernel
theorem seventhFactor : seventh 7=5040 := by decide +kernel

/-- The first nonzero derivative of the local escape test at the
reflection node of the exact velocity seed is -40H (eps W_x/a0)^4. -/
theorem returnCoefficient (H j : Rat) :
    5040*(-H*j^4/126) = -40*H*j^4 := by grind

/-- Forecast-score coefficient: one can equivalently use the score's
seventh Taylor term rather than interpreting the extrapolated score as
the exact finite-time graph evolution. -/
theorem seventhForecast (s H j : Rat) :
    (s^7/5040)*(-40*H*j^4) = -(H*j^4*s^7)/126 := by grind

end LQG.Canonical.CubicDustBrownSeventhResponse

import Std

namespace LQG.Canonical.CubicDustIncomingPacket

/-- Polynomial comparison for a positive square-root branch through quadratic
order. Its exact factorization fixes the shrinking-center normalization used
in the spectral remainder; x and y denote the root itself and its center. -/
theorem quadraticRootRemainder (x y : Rat) :
    8*y^3*(x-y) - 4*y^2*(x^2-y^2) + (x^2-y^2)^2 =
      (x-y)^3*(x+3*y) := by grind

/-- Fourth-root denominator for a strictly positive radicand, without any
assumption on strong commutation between different vertex roots. -/
theorem vertexFourthRoot (x y : Rat) :
    x^4-y^4=(x-y)*(x+y)*(x*x+y*y) := by grind

/-- Total budget for separately measured marginal failure probabilities;
no joint projection for the generally noncommuting readouts is assumed. -/
theorem errorBudget (a b eps : Rat) (ha : a ≤ eps/2) (hb : b ≤ eps/2) :
    a+b ≤ eps := by grind

end LQG.Canonical.CubicDustIncomingPacket

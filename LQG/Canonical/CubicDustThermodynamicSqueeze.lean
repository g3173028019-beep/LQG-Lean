import Std

namespace LQG.Canonical.CubicDustThermodynamicSqueeze

/-- The Mehler overlap of a thermal oscillator with its squeezed image:
after clearing (1-q^2), the 2-by-2 Gaussian determinant factorizes. -/
theorem weightedKernelDet (q s : Rat) :
    ((1+s^2)*(1+q^2))^2 - (2*(1+s^2)*q)^2 =
    ((1+s^2)*(1-q^2))^2 := by grind

/-- Ratio form of cosh squared minus sinh squared; s=e^r,
so s never vanishes in the application. This cleared version is polynomial. -/
theorem vacuumExcitationPartition (s : Rat) :
    (1+s^2)^2-(s^2-1)^2=4*s^2 := by grind

/-- Splitting a fixed positive total log-squeeze evenly minimizes the
two cosh factors; if s=e^r,t=e^u the cleared residual is (s-t)^2. -/
theorem pairwiseEvenSqueeze (s t : Rat) :
    (1+s^2)*(1+t^2)-(1+s*t)^2=(s-t)^2 := by grind

/-- At the weighted-number-cutoff optimum x=q^2=k/(d+k), clearing
denominators in the first derivative gives zero and the remaining
positive factor d+k. -/
theorem optimalWeightNumerator (d k x : Rat) :
    d*x - k*(1-x) = (d+k)*x-k := by grind

end LQG.Canonical.CubicDustThermodynamicSqueeze

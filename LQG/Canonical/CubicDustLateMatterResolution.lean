import Std

namespace LQG.Canonical.CubicDustLateMatterResolution

/-- A=1+beta², y=sin² b. These are, respectively, the signed dust
energy factor of HLL v3 Eq. (66) and the square of the proper
Hubble factor from its actual graph Eq. (63). -/
def energyFactor (A y : Rat) : Rat := y*(1-A*y)
def rateFactor (A y : Rat) : Rat := y*(1-y)*(1-2*A*y)^2

/-- Exact deficit visible in the Hubble-inferred dust charge.
It starts at y² with the strictly positive coefficient 1+3 A. -/
theorem rateDefect (A y : Rat) :
    energyFactor A y-rateFactor A y =
      (1+3*A)*y^2-(4*A+4*A^2)*y^3+4*A^2*y^4 := by
  unfold energyFactor rateFactor
  grind

/-- Uniformly on 0≤y≤1 the dimensionless positive-branch mass
polynomial has its maximum at y=1/(2 A) for physical A>1. -/
theorem turnaroundDiscriminant (A y : Rat) :
    1-4*A*energyFactor A y = (1-2*A*y)^2 := by unfold energyFactor; grind

/-- Lagrange inversion: for j=2,3 the first two nontrivial
inverse-calibration coefficients, computed directly from coefficient
extraction of (1-y)^(-j)(1-2Ay)^(-(2j-1))/j. -/
theorem inverseCoefficientTwo (A : Rat) : (2+3*(2*A))/2=1+3*A := by grind
theorem inverseCoefficientThree (A : Rat) :
    (6+3*5*(2*A)+15*(2*A)^2)/3=2+10*A+20*A^2 := by grind

/-- Exact resolved finite graph witness. Set beta=1, a=16, n=512,
Lambda/3=255/256, sin² b=1/1024. Graph mass here means kappa M/6. -/
def witnessMass : Rat :=
  16^3*(energyFactor 2 (1/1024)/(1/32)^2-255/256)
def witnessHubbleSq : Rat :=
  rateFactor 2 (1/1024)/(1/32)^2
def witnessInferred : Rat :=
  16^3*(witnessHubbleSq-255/256)

theorem positiveOriginalMass : witnessMass=8 := by decide +kernel
theorem actualHubble : witnessHubbleSq=66520575/67108864 := by decide +kernel
theorem negativeGRInference : witnessInferred= -326145/16384 := by decide +kernel

end LQG.Canonical.CubicDustLateMatterResolution

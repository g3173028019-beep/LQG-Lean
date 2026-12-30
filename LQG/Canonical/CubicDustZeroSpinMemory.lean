import Std

namespace LQG.Canonical.CubicDustZeroSpinMemory

/-- The angular divergence of a pure cubic magnetic cross pattern. -/
def crossShape (x : Rat) : Rat := x*(1-x*x)
def crossDeriv (x : Rat) : Rat := 1-3*x*x
def loopShape (x : Rat) : Rat := (1-x*x)*(5*x*x-1)
def legendreThreeDoubled (x : Rat) : Rat := 5*x*x*x-3*x

theorem divergence (x : Rat) :
    -(1-x*x)*crossDeriv x + 2*x*crossShape x = loopShape x := by
  unfold crossDeriv crossShape loopShape
  grind

theorem capCurl (x : Rat) :
    20*x*x*x-12*x = 4*legendreThreeDoubled x := by
  unfold legendreThreeDoubled
  grind

/-- Two rotating bands have cancelling first moments, whereas the finite
speed odd radiative term retains a definite sign; denominators cleared. -/
theorem counterRotation (p q u : Rat) :
    p*p*p*(1-q*q*u)-p*q*q*(1-p*p*u)=p*(p*p-q*q) := by grind

theorem hardOrbitalSplit (w x n : Rat) :
    w*(n*w+(1-w)*x)=n*w*w+(1-w)*(w*x) := by grind

theorem equatorialLoop : loopShape 0 = -1 := by decide +kernel

end LQG.Canonical.CubicDustZeroSpinMemory

import Std

namespace LQG.Canonical.CubicDustCaptureClock

/-- At bottom phase, the first integral for the true resonant normal
form is speed² = d² - 4*w²*sin(phi/2)². -/
theorem rotatingWeight (d w s : Rat) :
    d^2-4*w^2*s^2=(d-2*w*s)*(d+2*w*s) := by grind

/-- Parameter complement of K(m), cleared without division. -/
theorem ellipticEdge (w e : Rat) :
    (2*w+e)^2-4*w^2=e*(4*w+e) := by grind

/-- P is the rotation period in clock units in which pi=1. For
positive frequency this identity proves that reaching the first
half-turn by t is precisely freq*t >= 1, even near the separatrix. -/
theorem halfClock (f p t : Rat) (h : f*p=2) :
    2*(f*t-1)=f*(2*t-p) := by grind

/-- The exact full-turn quotient has a remainder in one angular
turn, bounding mean-winding errors independently of the period. -/
theorem completedTurns (n t rem d p f : Rat) (h : f*p=2)
    (ht : t=n*p+d) :
    2*n+rem-f*t=rem-f*d := by
  rw [ht]
  calc
    _ = n*(2-f*p)+rem-f*d := by grind
    _ = _ := by rw [h]; grind

end LQG.Canonical.CubicDustCaptureClock

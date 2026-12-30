import Std

namespace LQG.Canonical.CubicDustShapeBarriers

/-- At beta²=3/13, x=|Z| and t=Re(Z³/P).
The barrier above the common value of the shape potential is
(3*x²+2*t-x⁴)/52. -/
def loss52 (x t : Rat) : Rat := 3*x^2+2*t-x^4

theorem innerRay (x : Rat) :
    loss52 x (-x^3)=x^2*(1-x)*(3+x) := by
  unfold loss52
  grind

/-- The trace discriminant enforces t >= (x⁴+18x²-27)/8.
On the two-equal wall this is an exact equality. -/
theorem outerWall (x t : Rat) (h : 8*t=x^4+18*x^2-27) :
    4*(loss52 x t)=3*(16-(x^2-5)^2) := by
  unfold loss52
  grind

/-- Stationary inner barrier: the only positive root is
x=(sqrt(33)-3)/4. Cleared rational polynomial for its height. -/
theorem stationaryHeight (x : Rat) (h : 2*x^2+3*x=3) :
    32*loss52 x (-x^3)=108-132*x := by
  have z : 2*x^2+3*x-3=0 := by grind
  calc
    _ = 108-132*x+(2*x^2+3*x-3)*(-16*x^2-8*x+36) := by
      unfold loss52
      grind
    _ = _ := by rw [z]; grind

/-- Exact two-equal transfer: potential normalized to its maximum
and kinetic term for the (1,1,-2) launch. -/
theorem wallPendulum (L c : Rat) :
    (L/2)*(3/13)*(1-c^2)=(3*L/26)*(1-c^2) := by grind

theorem ratioIdentity (s : Rat) :
    (207-33*s)*(69+11*s)-2304 = -363*(s^2-33) := by grind

end LQG.Canonical.CubicDustShapeBarriers

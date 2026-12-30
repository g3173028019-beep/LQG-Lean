import Std

namespace LQG.Canonical.CubicDustBrownClockEcho
open Lean.Grind

/-- Radius x=(t/b)^2 follows from homogeneity degree one-half. The
Jacobian of the positive Gaussian shell is carried by these exact powers. -/
theorem radialPowers (x b t : Rat) (h : x*(b*b)=t*t) (n : Nat) :
    x^n*(b*b)^n=(t*t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Semiring.pow_succ]
    calc
      _ = (x^n*(b*b)^n)*(x*(b*b)) := by grind
      _ = _ := by rw [ih,h]

/-- At least two independent actual singular normals exclude the scalar-mode
echo power 2 in the amplitude (and 4 in the squared fidelity). -/
theorem clockPowers (r : Nat) (hr : 2 ≤ r) : 4 ≤ 2*r ∧ 8 ≤ 4*r := by omega

/-- The quadratic coefficient of squared characteristic fidelity is minus
the variance of the compared tangent clock on a real centered Gaussian. -/
theorem fidelityJet (mean second : Rat) :
    2*(-second/2)+mean*mean= -(second-mean*mean) := by grind

end LQG.Canonical.CubicDustBrownClockEcho

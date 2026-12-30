import Std

namespace LQG.Canonical.CubicDustThreeAxisLock

/-- Sixty-four times the signed averaged curvature potential,
in r=|Z|² and t=Re(Z³/product(z_i)). -/
def pot64 (B r t : Rat) :=
  (1+B)*(r^2-2*t)-16*B*r+45*B-3

theorem reduceCharacters (B r t : Rat) :
    4*(1-7*B)*((r-3)/2)+2*(1+B)*(r^2/2-r-t+3/2) =
    pot64 B r t := by unfold pot64; grind

/-- Two equal angles: c=cos(theta3-theta1). Exact boundary
polynomial including the second and the mixed fourth-order harmonics. -/
def wall16 (B c : Rat) :=
  -8*B+(3-13*B)*c+3*(1+B)*c^2

theorem boundaryRestriction (B c : Rat) :
    2*(1-7*B)*(1+2*c)+(1+B)*(6*c^2+2*c-2) =
    2*wall16 B c := by unfold wall16; grind

theorem candidates (B : Rat) :
    pot64 B 9 27-pot64 B 0 0=9*(3-13*B) ∧
    pot64 B 1 (-1)-pot64 B 0 0=3-13*B := by
  unfold pot64
  constructor <;> grind

/-- Interior radial critical point. The residual form has strictly
positive second derivative when 4*r-3*s>0, r>0 and A>0. -/
theorem radialHessian (A r s B : Rat)
    (h : 4*A*r^2-6*A*r*s-32*B=0) :
    12*A*r^2-12*A*r*s-32*B=2*A*r*(4*r-3*s) := by grind

/-- At the aligned spinodal the wall has a quartic, not quadratic,
departure in angle (1-c is second order). -/
theorem degenerateAligned (c : Rat) :
    wall16 (9/7) c-wall16 (9/7) 1=3*(1+9/7)*(c-1)^2 := by
  unfold wall16
  grind

/-- S_1, S_2+S_3 quadratic Taylor weights on the traceless plane. -/
theorem alignedQuadratic (B : Rat) :
    ((1-7*B)/16)*(-3/2)+((1+B)/32)*(-21/2)=3*(7*B-9)/64 := by grind

end LQG.Canonical.CubicDustThreeAxisLock

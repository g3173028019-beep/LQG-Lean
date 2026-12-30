import Std

namespace LQG.Canonical.CubicDustSzekeresCaustic

/-- U=1−3kt/2, w=r k', d=r max(E'/E).
The dipole angular Jacobian first vanishes when the following *affine*
proper-time function vanishes, as long as the shell has not focused. -/
def margin (k w d t : Rat) : Rat := (1-d)*(1-3*k*t/2)-t*w

theorem exactLocalClock (k w d T t : Rat) (chosen : margin k w d T=0) :
    margin k w d t=((1-d)*3*k/2+w)*(T-t) := by
  unfold margin at *
  grind

/-- A smooth strictly radial minimum T+a y² of the material crossing
time gives the radial quadratic piece of the true first caustic. -/
theorem quadraticRadialClock (k w d T t a y : Rat)
    (chosen : margin k w d (T+a*y*y)=0) :
    margin k w d t=((1-d)*3*k/2+w)*(T-t+a*y*y) := by
  unfold margin at *
  grind

/-- Restoring the angle away from the maximum adds another nonnegative
quadratic-order term: 1−cos θ. It is not a simultaneous two-sphere
crossing. The original spin/triad data do not replace this Jacobian. -/
theorem trueAngularMargin (k w d t u : Rat) :
    (1-d*u)*(1-3*k*t/2)-t*w =
      margin k w d t + d*(1-3*k*t/2)*(1-u) := by
  unfold margin
  grind

/-- The numerator of the true spacetime Ricci curvature is nonzero at
the would-be crossing whenever the positive mean density rises outward
in the chosen annulus. It is not merely a coordinate loss of rank. -/
theorem nonzeroDensity (k w d : Rat) (hk : 0<k) (hw : 0<w)
    (hd : d<1) : 0<3*k*k*(1-d)+2*k*w := by
  have a := Rat.mul_pos (Rat.mul_pos hk hk) (show 0<1-d by grind)
  have b := Rat.mul_pos hk hw
  grind

/-- With the actual proper-volume factor D, quadratic distance in 3
spatial directions and *linear* material time, the radial Mellin power
for the spacetime action is 5/2−p; integration in time converges
exactly if this exceeds −1. -/
theorem trueMomentThreshold (p : Rat) :
    (-1 < 5/2-p) ↔ p<7/2 := by grind

end LQG.Canonical.CubicDustSzekeresCaustic

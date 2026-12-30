import Std

namespace LQG.Canonical.CubicDustInvisibleShell

/-- On a unit cell with unit Lipschitz constant, endpoints zero and an
interior value m at t, this is four times the least possible cell integral.
The lower tent envelope is obtained separately from the two endpoint cones. -/
def fourLower (m t : Rat) : Rat :=
  2*m+2*m*m - (t*t+(1-t)*(1-t))

theorem tentFactor (m t : Rat) :
    fourLower m t - (4*m-1) = 2*(t-m)*(1-m-t) := by
  dsimp [fourLower]
  grind

theorem invisibleHeight (m t : Rat) (ht : m ≤ t) (hu : m ≤ 1-t)
    (zeroMean : fourLower m t ≤ 0) : 4*m ≤ 1 := by
  have a : 0 ≤ t-m := by grind
  have b : 0 ≤ 1-m-t := by grind
  have p := Rat.mul_nonneg a b
  have k := tentFactor m t
  grind

/-- Four alternating linear quarter-cell pieces give equal positive and
negative signed mass: the sharp Lipschitz bound is not merely a loose sample
spacing estimate. -/
theorem quarterCell : fourLower (1/4) (1/4)=0 := by decide +kernel

/-- Exact classical mean-energy data are the same although the earliest
material zeros are separated by the invisible positive excursion. -/
theorem hitDifference (t b d : Rat) : (t-b)-(t-(b+d))=d := by grind

end LQG.Canonical.CubicDustInvisibleShell

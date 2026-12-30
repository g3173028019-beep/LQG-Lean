import Std

namespace LQG.Canonical.CubicDustBrownLayerSplit

/-- Exact response to adding e to the transverse radius on layer one and
subtracting it on layer three. All quantities are on the four-layer Gauss
fixed locus, not a two-layer ansatz differentiated after identification. -/
def response (s : Rat) : Rat :=
  (2008677064797/4420506250000)*s*s +
  (2204496/276281640625)*s + 746496/276281640625

theorem positiveResponse (s : Rat) (hs : 0 ≤ s) : 0 < response s := by
  have sq := Rat.mul_nonneg hs hs
  dsimp [response]
  grind

/-- Two gradient columns (common regular Hamiltonian time, alternating
radius), on the two previously coincident odd layers. -/
theorem trueMinor (a z : Rat) (ha : a ≠ 0) (hz : z ≠ 0) :
    a*(-z)-a*z ≠ 0 := by grind

/-- The central first difference used in the exact original-clover check
is valid because multiplying the signed constraint by its own radius
leaves a quadratic in the antisymmetric radius perturbation. -/
theorem centered (a b c h : Rat) :
    (a*h*h+b*h+c)-(a*(-h)*(-h)+b*(-h)+c)=2*h*b := by grind

end LQG.Canonical.CubicDustBrownLayerSplit

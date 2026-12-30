import Std

namespace LQG.Canonical.CubicDustStaggeredTensorPhase

/-- Component of the vector part of a true inter-layer yz plaquette:
the middle y link is based on the OTHER layer. sigma,tau are signs. -/
def component (s t u h v w k j : Rat) : Rat :=
  s*(u-h*(v+t*w))/2 - (k+t*j)/4

theorem interlayerSignedClover (u h v w k j : Rat) :
    (component 1 1 u h v w k j - component 1 (-1) u h v w k j -
      component (-1) 1 u h v w k j + component (-1) (-1) u h v w k j)/4 =
       -h*w/2 := by
  unfold component
  grind

def crossN (v d : Rat) : Rat :=
  60*v^6+208*v^5*d-183*v^4*d^2+252*v^3*d^3-262*v^2*d^4-68*v*d^5+73*d^6

/-- On 7/10 < c < 1 the homogeneous chart has just one change of signs;
Descartes plus opposite endpoint signs gives a unique simple root. -/
theorem positiveCrossSigns (a b : Rat) :
    crossN (7*a+10*b) (10*(a+b)) =
      -18464800*a^6 -112356840*a^5*b -225528300*a^4*b^2 -
      116240000*a^3*b^3 +165840000*a^2*b^4 +230400000*a*b^5 +
      80000000*b^6 := by
  unfold crossN
  grind

theorem negativeCrossSigns (a b : Rat) :
    -crossN (-(7*a+10*b)) (10*(a+b)) =
      166053920*a^6 +1329177960*a^5*b +4319472300*a^4*b^2 +
      7344232000*a^3*b^3 +6920640000*a^2*b^4 +3436800000*a*b^5 +
      704000000*b^6 := by
  unfold crossN
  grind

theorem plusZeros (c : Rat) :
    30*(30*c^2-34*c+9)=(30*c-17)^2-19 := by grind

/-- Energy difference on the nontrivial critical branch, after the
uniform variables and transverse hard momentum have been eliminated. -/
theorem pitchforkMass (T b : Rat) :
    (-T*b^2/6)*b^2/2 + T*b^4/24 = -T*b^4/24 := by grind

end LQG.Canonical.CubicDustStaggeredTensorPhase

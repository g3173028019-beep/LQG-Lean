import Std

namespace LQG.Canonical.CubicDustChiralBarberoCS

/-- SU2 generators have tr(t_i t_j)=-delta_ij/2. Up to V/(8*pi²),
the Chern--Simons density of a diagonal invariant connection with
coefficients b1,b2,b3 on a VII0 frame is given by this polynomial. -/
def cs (u v b1 b2 b3 : Rat) : Rat :=
  (u*b2^2+v*b3^2)/2-b1*b2*b3

def barbero (u v beta h d p : Rat) : Rat :=
  cs u v ((u+v)/2+beta*(h+d)) ((v-u)/2+beta*(h+p))
    ((u-v)/2+beta*(h-p))

/-- No small-amplitude expansion: at every time BOTH the beta and
beta³ terms cancel in the opposite-helicity half difference. -/
theorem oddConnection (u v beta h d p : Rat) :
    (barbero u v beta h d p-barbero (-u) (-v) beta h d p)/2 =
    (u-v)^2*(u+v)/4+beta^2*((u+v)*p^2-(u-v)*d*p) := by
  unfold barbero cs
  grind

/-- The intrinsic Chern--Simons density is exactly half of the
signed 11 frame component of Cotton here, not the full Cotton norm. -/
theorem intrinsicCotton (u v : Rat) :
    cs u v ((u+v)/2) ((v-u)/2) ((u-v)/2) =
    ((u-v)^2*(u+v)/2)/2 := by unfold cs; grind

/-- In units of 2Hlambda the limiting transverse rate and rod rate
are -(u-v)(u+v), (u-v)². The surviving squared-Immirzi coefficient
is nonzero even though the unscaled difference tends to zero. -/
theorem lateResponse (u v : Rat) :
    (u+v)*(-(u-v)*(u+v))^2-(u-v)*(u-v)^2*(-(u-v)*(u+v)) =
    2*(u-v)^2*(u+v)*(u^2+v^2) := by grind

end LQG.Canonical.CubicDustChiralBarberoCS

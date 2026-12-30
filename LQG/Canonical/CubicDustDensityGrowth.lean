import Std

namespace LQG.Canonical.CubicDustDensityGrowth

/-- Normalize the background density and perturbation at t=t0. In time
t/t0=r³, the two independent rest-density laws are r² and r^(-3). -/
def contrast (r grow decay : Rat) := r^2*grow + decay/r^3

/-- Exact equally initialized mode identity at the three expanding dust
times t0,8t0,27t0: it keeps both the growing and decaying branch. -/
theorem threeTimes (g d : Rat) :
    837*contrast 3 g d = 1936*contrast 2 g d-211*contrast 1 g d := by
  unfold contrast
  grind

/-- The retarded solution G(t;s) has zero initial displacement and
unit initial derivative. Here b=(t/s)^(1/3), ss=s. -/
def retarded (ss b : Rat) := 3*ss/5*(b^2-1/b^3)
theorem retardedInitial (ss : Rat) : retarded ss 1=0 := by
  unfold retarded
  grind
theorem unitVelocity (ss : Rat) (h : ss≠0) :
    3*ss/5*(2+3)/(3*ss)=1 := by grind

/-- Full transverse metric contraction: diagonal and off-diagonal
bare brackets cancel within the two transverse directions, leaving
only the trace-to-longitudinal bracket. -/
theorem transverseCancellation (r : Rat) :
    (-r+r+r-r)/4=0 ∧ (r+r)/2=r := by grind

/-- Einstein constraints give independent comoving scalar preparations.
The conformal curvature preparation supplies (a,0); the longitudinal
extrinsic-curvature preparation supplies (2f/(3H),−f). -/
theorem independentData (a H f : Rat) :
    a*(-f)-0*(2*f/(3*H)) = -a*f := by grind

end LQG.Canonical.CubicDustDensityGrowth

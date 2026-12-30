import Std

namespace LQG.Canonical.CubicDustGaussianFutureMesh

/-- Conformal normalization: density carries a^-3, current squared
a^-8, so the positive late rank statistic has no power of a left. -/
theorem cancelExpansion (a : Rat) : (a^8)^3=(a^3)^8 := by grind

/-- Two powers of the triad determinant remain in the exact
late-rank formula after clearing all denominators. -/
theorem cancelDensityWeight (d : Rat) : d^8=d^2*(d^2)^3 := by grind

/-- The physical face flux and SU2 exponential use the same
proper cell size d=a*mu, not the comoving cell size alone. -/
theorem properCell (a mu p b : Rat) :
    mu*(a*b)=(a*mu)*b ∧ mu^2*(a^2*p)=(a*mu)^2*p := by grind

/-- Two powers of mesh accuracy still dominate four redshifts
when the simultaneous run uses only half its admissible log-time. -/
theorem logWindow (c k H : Rat) (hc : c*(k+4*H)=1) :
    2-c*k-4*c*H=1 := by grind

end LQG.Canonical.CubicDustGaussianFutureMesh

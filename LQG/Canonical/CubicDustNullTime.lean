import Std
namespace LQG.Canonical.CubicDustNullTime
/-- The squared rest-energy relation for a local timelike cell. -/
theorem clock_mass (e s v : Rat) (h : v*v+s*s=1) :
    (-e)*(-e)-(e*v)*(e*v)=(e*s)*(e*s) := by
  calc
    _ = e*e*(1-v*v) := by grind
    _ = e*e*(s*s) := by rw [show 1-v*v=s*s by grind]
    _ = _ := by grind
/-- The null proper-time lines do not make this Lorentzian block degenerate:
a surviving longitudinal shift gives a negative determinant at epsilon=0. -/
def detLT (q j eps : Rat) := (-eps*eps)*q-(-j)*(-j)
theorem null_block (q j : Rat) : detLT q j 0= -(j*j) := by dsimp [detLT];grind
theorem affine_lapse (e s v c u : Rat) :
    (-e)*c - e*v*u = -e*(c+v*u) := by grind
/-- Rest density is O(epsilon²) while the null stress coefficient is finite. -/
theorem stress_balance (j n e eps : Rat) (hn : n≠0) (he : eps≠0) :
    (e*eps*eps/n)/(eps*eps) = e/n := by
  grind
end LQG.Canonical.CubicDustNullTime

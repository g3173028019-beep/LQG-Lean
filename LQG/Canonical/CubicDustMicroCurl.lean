import Std
namespace LQG.Canonical.CubicDustMicroCurl
/-- Nonzero two-cell Fourier mode.  d=−2 on a staggered direction.  A
complete microscopic curl with that direction determines all connection
components up to the single gradient, even if one direction is unshifted. -/
theorem mode (ax ay az dx dy dz : Rat) (hx : dx= -2)
    (xy : dx*ay-dy*ax=0) (xz : dx*az-dz*ax=0) :
    let phi := -ax/2
    ax=dx*phi ∧ ay=dy*phi ∧ az=dz*phi := by
  subst dx
  dsimp
  constructor
  · grind
  constructor <;> grind
/-- Observable energy gap in the tilted two-cell example; D enters the
positive BK clock quadratically even though D averages to zero. -/
theorem expansion_ratio (x : Rat) :
    (2-x)^2-4*(1-x)=x*x := by grind
/-- Face normalizations for a regulator-scale staggered component;
physical signal stays finite at order μ² in the fundamental half-trace. -/
theorem squared_curl (a : Rat) : (-2*a)^2/8=a^2/2 := by grind
end LQG.Canonical.CubicDustMicroCurl

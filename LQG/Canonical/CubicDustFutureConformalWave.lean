import Std

namespace LQG.Canonical.CubicDustFutureConformalWave

/-- Trace/nontrace damping of the true mixed second fundamental form
around de Sitter, with Lambda=3h^2. -/
theorem dampedExpansion (h H x t : Rat) :
    -(3*h+t)*(h+x)+3*h^2 = -3*h*x-h*t-t*x := by grind

/-- At k=1/2, H0=1 and Lambda=45/16 the Volterra kernel cannot
cancel the frozen tensor. -/
theorem freezeWindow :
    let C : Rat := 1/(6*(15/16))
    C=8/45 ∧ (1-2*C)/(1-C)=29/37 ∧
    1/(1-C)=45/37 ∧ 2*C<1 := by decide +kernel

/-- A signed forcing fixed point with nonnegative zero-wavenumber
limit b. Cross-multiplied estimate used for the all-time Duhamel bound. -/
theorem lowerFreeze (b r C : Rat) (h₁ : (1-C)*r ≥ (1-C)*b-C*b) :
    (1-C)*r ≥ (1-2*C)*b := by grind

/-- The tracefree helical pattern is a curl eigenvector. Antisymmetric
orientation is fixed so the (y,y) column has -cos and (z,z) has +cos. -/
theorem cottonNorm (w c s h : Rat) (hu : c*c+s*s=1) :
    2*((w^3*h*c/2)^2+(w^3*h*s/2)^2)=w^6*h^2/2 := by grind

/-- First terms of the geometric (inverse-root) volume integral:
alternating binomial terms integrated against y from 0 to 1. -/
theorem firstVolumeTerms (u : Rat) :
    (1/2 : Rat)*u/5-(3/8)*u^2/8+(5/16)*u^3/11 =
    u/10-3*u^2/64+5*u^3/176 := by grind

end LQG.Canonical.CubicDustFutureConformalWave

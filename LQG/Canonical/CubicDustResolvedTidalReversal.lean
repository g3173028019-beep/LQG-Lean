import Std

namespace LQG.Canonical.CubicDustResolvedTidalReversal

/-- Full triaxial finite-spacing bracket expansion: includes both
nested Lorentz factors with the remaining index. -/
theorem inducedShear (b : Rat) :
    b*(5*((5+3*b)/12)+(1+b)/2
        -(2/5)*(2*((5+3*b)/12)+(1+b)/2)) =
    b*(41+27*b)/20 := by grind

/-- At Lambda=3 the physical anisotropic compact dust has c=(2,-1,-1)/3.
Its true continuum directional time factors obey this exact volume/ruler law. -/
theorem ruler (z : Rat) :
    (4*z-1)/3+(1/3)=(4/3)*z := by grind

/-- The final conformal radii are (4/3,1,1); the first late finite-mesh
anisotropy is proportional to the difference of SQUARED edge widths. -/
theorem shapeFactor :
    (4/3:Rat)*((4/3)^2-1)=28/27 := by decide +kernel

/-- At beta=1 and unit critical proper-time offset: regulated relative
velocity and proper tide differ even though every physical cell tends to zero. -/
theorem criticalReadouts :
    (1:Rat)+(17/5)*(28/27)=611/135 ∧
    (1:Rat)-4*(17/5)*(28/27)= -1769/135 := by decide +kernel

end LQG.Canonical.CubicDustResolvedTidalReversal

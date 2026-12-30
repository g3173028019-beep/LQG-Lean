import Std

namespace LQG.Canonical.CubicDustBalancedMeshTide

/-- Integrated proper-spacing variation of the three-direction HLL clock. -/
theorem frozenMismatch :
    -((25:Rat)/10+236/7-1755/6+620/4+208)/1152 = -83/896 :=
  by decide +kernel

/-- Density-relative velocity and tide after balancing the cell counts alone. -/
theorem secondBoundary :
    (1:Rat)+(8/3)*(17/5)*(-83/896)=269/1680 ∧
    (1:Rat)-(32/3)*(17/5)*(-83/896)=1831/420 := by decide +kernel

/-- Error after compensating the initial source is controlled by the
proper cell size mu*b, even at late, growing volume b^3. -/
theorem properBound (mu b : Rat) :
    b^2*(mu^2+mu^4*b^2)=(mu*b)^2+(mu*b)^4 := by grind

end LQG.Canonical.CubicDustBalancedMeshTide

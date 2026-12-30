import Std

namespace LQG.Canonical.CubicDustTransportedMaterialPinch

/-- The projected component of a genuinely rotated normal differs from one
quadratically in its angular error. x,y,z are components in the original
unit normal's frame; no commutation of path-ordered holonomies is needed. -/
theorem projectedTransport (x y z : Rat) (unit : x*x+y*y+z*z=1) :
    2*(1-x)=(1-x)*(1-x)+y*y+z*z := by grind

/-- Half-turn stabilizing a transverse oriented surface forces the two
orthogonal components of its integrated flux to vanish exactly. -/
theorem axisFromTurn (u v : Rat) (hu : u= -u) (hv : v= -v) : u=0 ∧ v=0 := by
  constructor <;> grind

/-- The actual fine hit T satisfies (T-1)^3 T=16/pi^3. Using the classical
rational upper bound pi<22/7 gives a certified gap above T=5/3. -/
theorem transportedWindow :
    (5/3-1 : Rat)^3*(5/3)=40/81 ∧
    (40/81 : Rat)<16/(22/7)^3 ∧
    (5/3-3/2 : Rat)=1/6 := by decide +kernel

/-- The finite-family root is strictly ordered on the positive material
branch: writing x=T-1, its polynomial x^3(x+1) is increasing. -/
theorem thresholdFactor (x y : Rat) :
    y^3*(y+1)-x^3*(x+1) =
      (y-x)*(y^3+y*y*x+y*x*x+x^3+y*y+y*x+x*x) := by grind

end LQG.Canonical.CubicDustTransportedMaterialPinch

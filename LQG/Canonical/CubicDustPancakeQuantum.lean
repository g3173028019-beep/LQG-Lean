import Std

namespace LQG.Canonical.CubicDustPancakeQuantum

/-- Along an off-center regular Einstein preparation delta=lambda*x^2+o(x^2),
P/x tends to u and r/x^2 tends to lambda+1/4. The term P^2/r therefore
remembers the approach direction at the common zero-volume phase point. -/
def residue (c u lam : Rat) : Rat := c*u*u/(lam+1/4)

theorem limitingSplit (c u : Rat) : residue c u 0 = 4*c*u*u := by
  dsimp [residue]
  grind

/-- The small-mesh unnormalized extremal single-layer clock gap coefficient. -/
theorem gapCoefficient :
    residue (50/9) (1/1024) 0 = (25/1179648 : Rat) := by decide +kernel

/-- Two values approached at one point cannot both be uniformly represented
by a single continuous lower symbol with a smaller error than half the gap.
The endpoint passage itself is analytical. -/
theorem halfGap (a b y err : Rat)
    (ha : y-a ≤ err) (hb : b-y ≤ err) : b-a ≤ 2*err := by grind

/-- The bounded energy meter f(E)=E/(1+E) preserves any nonzero charge gap.
This cleared form includes the factors that must be positive in the application. -/
theorem boundedMeter (a b x y : Rat)
    (ha : (1+a)*x=a) (hb : (1+b)*y=b) :
    (1+a)*(1+b)*(y-x)=b-a := by
  calc
    _ = (1+a)*((1+b)*y) - (1+b)*((1+a)*x) := by grind
    _ = _ := by rw [ha,hb]; grind

end LQG.Canonical.CubicDustPancakeQuantum

import Std

namespace LQG.Canonical.SzekeresNullCausticRuler

/-- The one-sided cubic inverse estimate uses the full interval, not just
an estimate for a pair based at the singular material point. -/
theorem positiveIntervalRemainder (u v : Rat) :
    4*(v^3-u^3)-(v-u)^3 = 3*(v-u)*(v+u)^2 := by grind

/-- Axis slope and normal map in the leading cusp jet. -/
def slope (a b tau r : Rat) := a*tau+b*r^2
def displacement (a b tau r : Rat) := a*tau*r+b*r^3/3
theorem secantJet (a b tau u v : Rat) :
    12*(displacement a b tau v - displacement a b tau u)
    = 12*a*tau*(v-u)+b*(v-u)^3+3*b*(v-u)*(v+u)^2 := by
  unfold displacement
  grind

/-- In tau=s^3, a transversely arriving photon has material radius c*s.
These are the genuine displacement and proper radial length coefficients. -/
theorem axialRayPullback (a b c s : Rat) :
    displacement a b (s^3) (c*s) = (b*c^3/3)*s^3+a*c*s^4 ∧
    slope a b (s^3) (c*s) = (b*c^2)*s^2+a*s^3 := by
  unfold displacement slope
  constructor <;> grind

/-- Both unit-speed signs give the SAME positive leading slope cubed. -/
theorem slopeCube (b c sign : Rat) (hs : sign^2=1)
    (hc : b*c^3 = -3*sign) : (b*c^2)^3 = 9*b := by
  calc
    (b*c^2)^3 = b*(b*c^3)^2 := by grind
    _ = 9*b := by rw [hc]; grind

/-- Eulerian axial PG chart and its inverse remain nondegenerate at
finite shift; a radial null velocity relative to the dust is ±1. -/
theorem pgDeterminant (v : Rat) : (v^2-1)-(-v)^2 = -1 := by grind
theorem nullVelocity (v w : Rat) (hw : w^2=1) :
    (v^2-1)-2*v*(v+w)+(v+w)^2=0 := by grind

/-- The finite derivative / 4/3-power optical correction is not a
claim that spacetime curvature is bounded. -/
theorem screenIndicial (C J : Rat) :
    (4/3:Rat)*(1/3)*(-(9/4)*C*J) = -C*J := by grind

end LQG.Canonical.SzekeresNullCausticRuler

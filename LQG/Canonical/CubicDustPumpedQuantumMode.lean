import Std

namespace LQG.Canonical.CubicDustPumpedQuantumMode

/-- Relative to the true log-area output, rate-only pump. r=|K|/|k|.
The cosine and sine coefficients multiply pump*probe v*v and v*q. -/
def beta (g r : Rat) := 2*g/(r^2*(r^2-4))
def gamma (g r : Rat) := -g/(r*(r^2-4))

theorem gainRelation (g r : Rat) (hr : r≠0) (hn : r^2-4≠0) :
    r*beta g r= -2*gamma g r := by
  unfold beta gamma
  grind

/-- Ratio without division by a physical amplitude that could vanish. -/
theorem conjugateVsDirect (g r : Rat) (hr : r≠0) (hn : r^2-4≠0) :
    (2+r)*(beta g r+gamma g r)=(2-r)*(beta g r-gamma g r) := by
  have h := gainRelation g r hr hn
  grind

/-- The area of the transmitted canonical plane equals direct gain
squared minus conjugating gain squared, not their sum. -/
theorem activePassive (r b c v : Rat) :
    r*v^2*((b-c)^2-(b+c)^2)/4 = -r*b*c*v^2 := by grind

/-- Difference of output second moments on one incoming quantum versus
its same-pump vacuum is instead the sum of both squared gains. -/
theorem occupationIncrement (r b c v : Rat) :
    r*v^2*((b-c)^2+(b+c)^2)/4=r*v^2*(b^2+c^2)/2 := by grind

theorem plusBeamUnit (v : Rat) :
    (9/2:Rat)^2*(v^2/4)/8 = (81/128)*v^2 := by grind

end LQG.Canonical.CubicDustPumpedQuantumMode

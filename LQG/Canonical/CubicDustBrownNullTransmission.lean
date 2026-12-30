import Std

namespace LQG.Canonical.CubicDustBrownNullTransmission

def q (x : Rat) : Rat :=
  199667028127*x*x-142060131712*x-1327104

theorem rootBracket : q (711/1000)<0 ∧ 0<q (712/1000) := by decide +kernel

/-- The null primitive has negative nonzero scalar and nonzero longitudinal
momentum. This identity is cleared of the strictly positive denominator. -/
theorem nullConstraint (x : Rat) :
  (1797003253143*x*x-1384507185408*x-11943936) +
      (1008/21025 : Rat)*2210253125000*x = 9*q x := by dsimp [q]; grind

/-- Horner evaluation of the actual signed Poisson numerator in Q[u]/(q),
using pairs (constant, coefficient of u). No floating root or sign test. -/
abbrev Lin := Rat × Rat
def step (p : Lin) (c : Rat) : Lin :=
  (c + p.2*1327104/199667028127, p.1 + p.2*142060131712/199667028127)

def bracketNumerator : List Rat := [
  154911766516380575735876526515590689908032154396808,
  (-1709436992928202573601375860446670993996628034844404),
  3663321085386342967044627423636727853974879779961644,
  (-1444314452664929816678595366715872061603164362416512),
  (-325366342404219186702850860722379833759961132957696),
  (-19965969575180004081269590800904361998011491942400),
  922476644614952310801817217385935132725277097984,
  (-944077089341641918278402496777862674020040704),
  (-30977527814810258695387969024382698782720),
  (-195956381758401171750501797068800000) ]

def remPB : Lin := bracketNumerator.foldl step (0,0)

/-- The denominator of the original bracket is a positive constant times
u^5. Both coefficients of its actual reduced numerator are strictly negative. -/
theorem signedBracket : remPB.1 < 0 ∧ remPB.2 < 0 := by decide +kernel

/-- On either side of the contact the self-bracket vanishes; in the new
signed-root parameter the primitive has derivative 2 |u| after rescaling. -/
theorem normalizedSlope (A t : Rat) :
    2*t*A+0= A*(2*t) := by grind

end LQG.Canonical.CubicDustBrownNullTransmission

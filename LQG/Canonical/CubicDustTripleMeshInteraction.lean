import Std

namespace LQG.Canonical.CubicDustTripleMeshInteraction

/-- Global-bracket derivative at a cell with independent physical edge
areas, before imposing the separable rectangular array. l0 has been
averaged along its own periodic edge direction and equals x here. -/
theorem oppositeDerivative (x a b : Rat) :
    -x*(2*x+a+b)+a*(3*x+b)+b*(3*x+a) =
    4*a*b-2*(a-x)*(b-x) := by grind

/-- The normalized centered rectangular contrasts t_sigma. -/
def odds (x d : Rat) := d^2/(x^2-d^2)
theorem parityMeans (x d : Rat) (hp : x+d≠0) (hm : x-d≠0)
    (hn : x^2-d^2≠0) :
    (d/(x+d)-d/(x-d))/2 = -odds x d ∧
    (d^2/(x+d)+d^2/(x-d))/2 = x*odds x d := by
  unfold odds
  constructor <;> grind

/-- The pair cross term in the signed mean vanishes while the first
three-direction contribution is positive if all odds are positive. -/
theorem tripleCoefficient (x u v w : Rat) :
    x*u*((-v)*(-w))+x*v*((-w)*(-u))+x*w*((-u)*(-v))
    = 3*x*u*v*w := by grind

def threshold (B t : Rat) := t^3-2*(1+B)*t^2-2*t+2
theorem doubleShrinking (B t : Rat) (h : 1-t ≠ 0) :
    (1-t)*(2-t^2*(1+(1+2*B)/(1-t)))=threshold B t := by
  unfold threshold
  grind

theorem staticCriticalBrackets :
    0<threshold (3/13) (633/1000) ∧ threshold (3/13) (634/1000)<0 ∧
    0<threshold (361/6400) (673/1000) ∧ threshold (361/6400) (674/1000)<0 := by
  decide +kernel

/-- Once only the double-shrinking quarter changes sign the positive
physical energy differs by minus half of its ORIGINAL signed value. -/
theorem singleQuarterFlip (neg plus pm mp : Rat) :
    ((-neg)+plus+pm+mp)/4-(neg+plus+pm+mp)/4 = -neg/2 := by grind

end LQG.Canonical.CubicDustTripleMeshInteraction

import Std

namespace LQG.Canonical.CubicDustIsolatedTipEvolution

/-- Full local signed-energy derivatives from the independent rectangular
co-triad and global Lorentz insertions at the checkerboard upper turn. -/
def transverseSlope : Rat :=
  let B : Rat := 7/18
  let s : Rat := -3/5
  let c : Rat := 4/5
  ((1+B)*(s*c)^2*(1-(1+8/5)*(3/8)/2)-B*s^2)/(3*B) -
    (243/700)*(8/5)

def verticalSlope : Rat :=
  let B : Rat := 7/18
  let s : Rat := -3/5
  let c : Rat := 4/5
  ((1+B)*(s*c)^2-B*s^2)/(3*B)-243/700

theorem derivatives :
    transverseSlope= -468/875 ∧ verticalSlope= -27/140 ∧
    -2*transverseSlope/verticalSlope= -416/75 := by decide +kernel

def split (sx sy : Rat) : Rat :=
  (sx+sy)*transverseSlope + verticalSlope*(-416/75)

/-- After tuning the third material contrast, exactly one of the four
former contacts is left zero; the other three gain strictly positive mass. -/
theorem splitTangents :
    split 1 1=0 ∧ split 1 (-1)=936/875 ∧ split (-1) 1=936/875 ∧
    split (-1) (-1)=1872/875 := by decide +kernel

/-- On the two-step torus both routes to a neighboring site traverse
different original i-links, but vary the SAME remote j-link. Signed clover
subtraction cancels the common j coefficient and doubles the i coefficient. -/
theorem doubleRoute (s c : Rat) :
    (s*s-(-(s*s)))/4=s*s/2 ∧
    ((1+c*c)-(1+c*c))/4=0 ∧
    ((1+c)*s-(-(1+c)*s))/4=(1+c)*s/2 := by grind

theorem actualCloverMinor :
    let d : Rat := -( (-3/5 : Rat)^2 )/2
    d= -9/50 ∧ d^3= -729/125000 ∧ d≠0 := by decide +kernel

/-- Actions of the two arms after the real first-order clock translation;
p represents pi. Normalized away here is the shared nonzero speed. -/
theorem pulseGap (p r : Rat) :
    p*r^2/2-r^2=(p/2-1)*r^2 := by grind

end LQG.Canonical.CubicDustIsolatedTipEvolution

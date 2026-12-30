import Init.Grind
/-! Real oriented Regge edge equations after inserting an actual bulk
vertex into the curved spacelike hinge of the four-cell ball. -/
namespace LQG.Continuum.ReggeHingeRefinementVacuumResidual

def massNum (a b c d : Rat) : Rat := a*b+b*c+d^2*(a*c+b*c)

theorem radialA (a b c d : Rat) :
  a*b*(a+c)+a*c*(a+b)*d^2 = a*massNum a b c d := by
  unfold massNum; grind

theorem radialB (a b c d : Rat) :
  a*b^2+b^2*c+b*c*(a+b)*d^2 = b*massNum a b c d := by
  unfold massNum; grind

theorem radialC (a b c d : Rat) :
  b*c*(a+c)+(a*c^2+b*c^2)*d^2 = c*massNum a b c d := by
  unfold massNum; grind

theorem sharpSimplexMinimumIdentity (a b c x y z : Rat) :
  (a+b+c)*(b*c*x^2+a*c*y^2+a*b*z^2)-a*b*c*(x+y+z)^2 =
  c*(b*x-a*y)^2+b*(c*x-a*z)^2+a*(c*y-b*z)^2 := by grind

theorem barycentricEdgeNumerator (d : Rat) :
  (2+2*d^2)/4=(1+d^2)/2 := by grind

end LQG.Continuum.ReggeHingeRefinementVacuumResidual

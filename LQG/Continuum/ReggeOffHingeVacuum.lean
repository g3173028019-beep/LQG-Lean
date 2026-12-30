import Init.Grind

namespace LQG.Continuum.ReggeOffHingeVacuum

def normalGram (t z : Rat) : Rat := z*z-t*t
def mixedGram (t z u v : Rat) : Rat := z*v-t*u

theorem transverseGram (t z u v : Rat) :
  (mixedGram t z u v)^2-normalGram t z*normalGram u v=(t*v-z*u)^2 := by
  unfold mixedGram normalGram; grind

def detThree (a b c d e f g h i : Rat) : Rat :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def quadAdj (a b c d e f u v w : Rat) : Rat :=
  (d*f-e^2)*u^2+(a*f-c^2)*v^2+(a*d-b^2)*w^2+
  2*(c*e-b*f)*u*v+2*(b*e-c*d)*u*w+2*(b*c-a*e)*v*w

theorem borderedHessian (a b c d e f u v w s : Rat) :
  a*detThree d e v e f w v w s-b*detThree b e v c f w u w s
  +c*detThree b d v c e w u v s-u*detThree b d e c e f u v w =
  detThree a b c b d e c e f*s-quadAdj a b c d e f u v w := by
  unfold detThree quadAdj; grind

theorem boundarySchurScale (b q r p : Rat) (h : q=b*r) :
  b*(p-r*q)*(1/64)=(b*p-q*q)*(1/64) := by grind

theorem rootEnclosureFits :
  (1/10^52:Rat)+(1/10^6)*(1/10^25)<1/10^25 ∧
  (0:Rat)<1/10^25 ∧ (1/10^6:Rat)<1 := by decide +kernel

end LQG.Continuum.ReggeOffHingeVacuum

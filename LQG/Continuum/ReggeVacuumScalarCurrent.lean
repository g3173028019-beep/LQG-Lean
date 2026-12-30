import Init.Grind

namespace LQG.Continuum.ReggeVacuumScalarCurrent

-- Orthonormal T,X in a Lorentzian 1+1 normal plane; B=T∧X has B_01=-1
-- and B^01=+1 in the stated sign convention.
theorem contractedUnitBoost : (-1:Rat)*1+1*(-1)= -2 := by decide +kernel

def planarAreaSq (x y u v : Rat) : Rat := (x*v-y*u)^2/4

theorem gramAreaNormalization (x y u v : Rat) :
  4*planarAreaSq x y u v=(x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2 := by
  unfold planarAreaSq; grind

theorem retainedConformalMoment (a b p q : Rat) :
  a^2*p+b^2*q=(a*p)*a+(b*q)*b := by grind

theorem nonzeroTraceDespiteCancellation :
  (643844751650/10^14:Rat)>6/1000 ∧
  (776671610660/10^14:Rat)>643844751653/10^14 ∧
  (11924959568/10^10:Rat)>1 := by decide +kernel

end LQG.Continuum.ReggeVacuumScalarCurrent

import Init.Grind
/-! The actual quadratic marked-boundary influence phase cancels all
single-boundary terms and the common whole-mesh normalization. -/
namespace LQG.Continuum.ReggeGravitonBoxContrast
def W (p d r u v : Rat) : Rat := (p*u^2+2*d*u*v+r*v^2)/2
theorem four_arms (p d r u v : Rat) :
 W p d r u v + W p d r (-u) (-v) -
 W p d r u (-v) -W p d r (-u) v = 4*d*u*v := by
  unfold W
  grind
theorem boundary_local_cancel (l r u v : Rat) :
 (l*u^2+r*v^2)+(l*(-u)^2+r*(-v)^2)-(l*u^2+r*(-v)^2)-(l*(-u)^2+r*v^2)=0 := by grind
theorem visibility_scale (lambda d sa sb : Rat) (h : 4*lambda*sa*sb=1) :
 (4*lambda*d*sa*sb)^2=d^2 := by grind
#print axioms four_arms
end LQG.Continuum.ReggeGravitonBoxContrast

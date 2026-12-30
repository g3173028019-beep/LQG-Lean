import Init.Grind
/-! Two real nearest-layer couplings of the physical odd Hessian. A
mirror difference isolates the derivative of its phase for every mode. -/
namespace LQG.Continuum.ReggeGowdyOrientationProjector
theorem orientation_work (a b ap bp c s : Rat) :
 bp*s*(a+b*c)-(ap+bp*c)*b*s=(a*bp-ap*b)*s := by grind
theorem cross_norm (a b c s : Rat) (hu : c^2+s^2=1) :
 (a+b*c)^2+(b*s)^2=a^2+2*a*b*c+b^2 := by grind
theorem parity_selection (a b x y : Rat) :
 ((a*x-b*y)-(a*x+b*y))/2= -b*y := by grind
theorem reflected_weights (t c : Rat) :
 (1+2*t*c+t^2)-(1-2*t*c+t^2)=4*t*c := by grind
#print axioms orientation_work
#print axioms cross_norm
end LQG.Continuum.ReggeGowdyOrientationProjector

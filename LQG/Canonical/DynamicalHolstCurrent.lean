import Std
namespace LQG.Canonical.DynamicalHolstCurrent
open Lean.Grind Std
variable {R:Type} [Field R]
def twiceL (f v d j0 ji u:R):R:=f*(v^2-d^2)+2*j0*v+2*ji*d-2*u
def twiceH (f v d ji u:R):R:=f*(v^2+d^2)-2*ji*d+2*u
theorem legendre (f v d j0 ji u p μ:R)(hp:p=μ*(f*v+j0)):
 2*p*v-μ*twiceL f v d j0 ji u=μ*twiceH f v d ji u := by rw [hp]; unfold twiceL twiceH; grind
theorem constraintFlux (f v d j0 ji p μ:R)(hp:p=μ*(f*v+j0)):
 μ*v*(f*d-ji)+μ*(v*ji+j0*d)=p*d := by rw [hp]; grind
theorem currentDarboux (p μ h charge db θ:R):p*db-charge*(θ+μ*h*db)=(p-μ*h*charge)*db-charge*θ := by grind
theorem kineticCoordinate (s c f :R)(hyper:c^2-s^2=1)(metric:2*(1+s^2)*f=3):2*f*c^2=3 := by
 have h:=congrArg (fun a:R=>2*f*a) hyper; grind
#print axioms legendre
#print axioms constraintFlux
#print axioms kineticCoordinate
end LQG.Canonical.DynamicalHolstCurrent

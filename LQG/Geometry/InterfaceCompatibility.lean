import Std
namespace LQG.Geometry.InterfaceCompatibility
open Lean.Grind
variable {R:Type} [CommRing R]
theorem half_racah (t:R):((t+2)^2-t^2)*(t^2-(t-2)^2)*(4*t^2-t^2)*t^2=48*(t^2-1)*t^4:=by grind
theorem one_racah (j:R):(((j+2)^2-j^2)*(j^2-(j-1)^2)*((2*j+1)^2-j^2)*j^2)*(2*j+1)=4*(4*j^2-1)*j^2*(j+1)^2*(3*j+1) ∧ (((j+2)^2-(j+1)^2)*((j+1)^2-(j-1)^2)*((2*j+1)^2-(j+1)^2)*(j+1)^2)*(2*j+1)=4*(4*(j+1)^2-1)*j^2*(j+1)^2*(3*j+2):=by grind
theorem poisson_jac (A u v U V W:R):let T:=U*V-W^2;let du:= -2*u*V+2*W*(A+v);let dv:= -2*v*U+2*W*(A+u);4*u*(A+u)*T-U*((A+v)*dv-(A+u)*du)+2*u*W*dv=2*U*(U*v*(A+v)+V*u*(A+u)-2*W*u*v):=by grind
theorem bary_power (a b c x y z:R) (h:a+b+c=1):a*b*(x-y)^2+b*c*(y-z)^2+c*a*(z-x)^2=a*x^2+b*y^2+c*z^2-(a*x+b*y+c*z)^2:=by
 have hx:=congrArg (fun k:R=>k*(a*x^2+b*y^2+c*z^2)) h;grind
theorem examples : 3*((1:Rat)/2-1/4)^2=3/16 ∧ (1:Rat)/2-4/35=27/70:=by decide +kernel
#print axioms half_racah
#print axioms one_racah
#print axioms poisson_jac
#print axioms bary_power
#print axioms examples
end LQG.Geometry.InterfaceCompatibility

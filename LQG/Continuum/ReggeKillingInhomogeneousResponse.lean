import Init.Grind
/-! Bare fine-circle traction and the half-slab source variation. -/
namespace LQG.Continuum.ReggeKillingInhomogeneousResponse
theorem shell_mass (d a p l m : Rat) (h : d+p*a=0)
  (t : 8*l*m=d+a) : 8*l*m=(1-p)*a := by grind
theorem marked_derivative (l fl fp d q v : Rat) (h : (fl+d)*q+fp*v=0) :
 fl*q+d*q = -fp*v := by grind
theorem reduced_quadratic_response (b k c a : Rat) (h : b*k = -c) :
 b*k^2+2*k*c+a=a+k*c := by grind
/-- Three local Gram coefficients giving two equal mixed masses
and the third opposite diagonal, including the deficit Hessian. -/
theorem prism_limit (g dd m p q : Rat)
 (a : p= -g-dd) (b : q = -g-dd) (h : m=2*g+2*dd) :
 p=q ∧ p+q+m=0 := by grind
#print axioms reduced_quadratic_response
end LQG.Continuum.ReggeKillingInhomogeneousResponse

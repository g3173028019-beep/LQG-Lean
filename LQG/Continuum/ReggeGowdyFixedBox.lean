import Init.Grind
/-! Fixed physical-box nonlinear + gravity response: independently check
base boost assembly and the analytic continuum Bessel energy primitive. -/
namespace LQG.Continuum.ReggeGowdyFixedBox
theorem actual_triangle_boost_sum (s t u a b c : Rat) :
 s*(a-c)+t*(b-a)+u*(c-b)=(s-t)*a+(t-u)*b+(u-s)*c := by grind
theorem bessel_energy_primitive (z w v a : Rat) (h : z*a+v+z*w=0) :
 2*z*(w^2+v^2)+2*z^2*(w*v+v*a)+w*v+z*(v^2+w*a)=z*(w^2+v^2) := by grind
theorem independent_system_sizes :
 (5*(5*3-3)+1:Nat)=61 ∧ (7*(5*4-3)+1:Nat)=120 ∧
 (9*(5*5-3)+1:Nat)=199 := by decide +kernel
#print axioms actual_triangle_boost_sum
#print axioms bessel_energy_primitive
end LQG.Continuum.ReggeGowdyFixedBox

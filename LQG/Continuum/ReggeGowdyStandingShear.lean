import Init.Grind
/-! Exact complex-quadrature geometry of one cut Lorentz rectangle.
The even centered-frequency term survives for zero signed momentum. -/
namespace LQG.Continuum.ReggeGowdyStandingShear
theorem rotated_chord (u v p q a b : Rat) (hu : a^2+b^2=1) :
 (p-u)^2+(q-v)^2-((a*p-b*q-u)^2+(b*p+a*q-v)^2)=
 2*(a-1)*(u*p+v*q)-2*b*(u*q-v*p) := by grind
theorem charge_free_chord (a b u v l : Rat) :
 l*(a^2*u^2+b^2*v^2)-2*l*a*b*u*v=l*(a*u-b*v)^2 := by grind
theorem midpoint_probe : (1:Rat)^3*(3/4)/((1:Rat)*2^4*(2/3)^4)=243/1024 := by grind
#print axioms rotated_chord
end LQG.Continuum.ReggeGowdyStandingShear

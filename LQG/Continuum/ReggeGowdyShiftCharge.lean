import Init.Grind
/-! Exact triangular proper-area Hessian identities underlying the
spatial charge test; isolate the antisymmetric forward-frequency
quadrature rather than a kinematic model constraint. -/
namespace LQG.Continuum.ReggeGowdyShiftCharge
theorem horizontal_heights (l h b : Rat) (s : Rat) (hs : s^2=1) :
 -(l+s*h*b)+s*b*(h+s*l*b)= -l*(1-b^2) := by grind
theorem paired_proper_areas (l h z : Rat) :
 (1+l*z/h)*(l-h*z)*h+(1-l*z/h)*(l+h*z)*h=
 2*l*h*(1-z^2) := by
 by_cases hn : h=0 <;> grind
theorem mean_standing_cancellation (lam a b c d : Rat) :
 lam*(a^2*c^2+b^2*d^2)-2*lam*a*b*c*d=lam*(a*c-b*d)^2 := by grind
theorem genuine_marked_recoil (u x : Rat) (hu : 16*u= -81*x)
 (hj : 3*x= -16) : u=27 := by grind
#print axioms paired_proper_areas
#print axioms genuine_marked_recoil
end LQG.Continuum.ReggeGowdyShiftCharge

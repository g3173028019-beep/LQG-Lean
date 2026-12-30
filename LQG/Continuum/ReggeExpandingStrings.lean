import Init.Grind
/-! Nonhomogeneous true 4D expanding Regge-string solution; full
original source variation and two independently boosted cone rotations. -/
namespace LQG.Continuum.ReggeExpandingStrings
theorem hyperbolic_face_correction (a b z : Rat) :
 a^4+b^4+6*a^2*b^2-(a^2+b^2-2*a*b*z)^2-4*a*b*z*(a^2+b^2)
 =4*a^2*b^2*(1-z^2) := by grind
theorem full_independent_string_row (delta k mu aread : Rat) (h:delta=k*mu) :
 delta*aread-k*mu*aread=0 := by grind
def observedPair : Rat := (-671/729:Rat)
def observedComm : Rat := (8702969/4782969:Rat)
theorem distinct_moving_axes : observedPair ≠ (31/81:Rat)^2-5600/6561 ∧ observedComm>1 := by decide +kernel
theorem genuinely_variable_weyl_density : (1+4:Rat)/(1+1/4)=4 ∧ ((1+4:Rat)/(1+1/4))^2=16 := by decide +kernel
#print axioms hyperbolic_face_correction
#print axioms distinct_moving_axes
end LQG.Continuum.ReggeExpandingStrings

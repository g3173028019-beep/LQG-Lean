import Init.Grind
/-! Finite algebra of a transported SU(2) Bianchi curvature fluctuation
on one actual physical-box cube, following the specified shelling. -/
namespace LQG.Continuum.HanNonabelianBianchi
def u (r : Rat) := -5*r^2+4*r+4
def v (r : Rat) := 4*r*(4-r)*(1-r)^2
theorem six_face_zero_mode (r : Rat) :
    2+(-2+4*r)+4*(-r)=0 := by grind
theorem paired_variance (r : Rat) :
    2-(-2+4*r)=4*(1-r) ∧ 2+(-2+4*r)-2*(-r)=6*r := by grind
theorem fourth_cumulant (a b : Rat) :
    24*((a+b)^2-a*b)-3*(2*(a+b))^2=12*(a^2+b^2) := by grind
theorem normalized_radial_second (a b : Rat) :
    6*(a^2-b^2)=6*(a+b)*(a-b) := by grind
#print axioms six_face_zero_mode
#print axioms fourth_cumulant
end LQG.Continuum.HanNonabelianBianchi

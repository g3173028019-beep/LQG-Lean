import Lean
namespace LQG.SpinFoam.MelonTransverseFock
open Lean.Grind
variable {K : Type} [CommRing K]
theorem singular_loss (g t : K) :
 (1+t^2)^2+g^2*(1-t^2)^2-4*t^2=(1+g^2)*(1-t^2)^2 := by grind only
theorem two_walls_det (x y a b c : K) :
 (x^2+a^2+b^2)*(y^2+b^2+c^2)-(b*(a+c))^2=
 x^2*y^2+x^2*(b^2+c^2)+y^2*(a^2+b^2)+(a*c-b^2)^2 := by grind only
theorem jacobi_overlap_weights (z t y : K) : z*y+t*(z+t+y)=(z+t)*(t+y) := by grind only
#print axioms two_walls_det
end LQG.SpinFoam.MelonTransverseFock

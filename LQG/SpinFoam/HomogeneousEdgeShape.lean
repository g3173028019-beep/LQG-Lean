import Lean
namespace LQG.SpinFoam.HomogeneousEdgeShape
open Lean.Grind
variable {K : Type} [CommRing K]
theorem pairHeight (d u b c x y : K) :
 (d*u+b*x+c*y)*(d*u-b*x-c*y) = d^2*u^2-(b*x+c*y)^2 := by grind only
theorem axialHeight (ch sh a : K) (h : ch^2-sh^2=1) :
 (ch+a*sh)*(ch-a*sh) = 1+(1-a^2)*sh^2 := by grind only
theorem transverseForm (b c x y : K) :
 (x^2+y^2-(b*x+c*y)^2)+(x^2+y^2-(b*x-c*y)^2) =
 2*(1-b^2)*x^2+2*(1-c^2)*y^2 := by grind only
theorem heightGap (ch sh a : K) (h : ch^2-sh^2=1) :
 (ch-a*sh)^2-(1-a^2) = (sh-a*ch)^2 := by
 have h' : a^2*(ch^2-sh^2)=a^2 := by rw [h]; grind only
 grind only
#print axioms transverseForm
end LQG.SpinFoam.HomogeneousEdgeShape

import Lean
namespace LQG.SpinFoam.VirtualReggeShellGram
open Lean.Grind
variable {K : Type} [CommRing K]
def gram3 (a b c : K) : K := 1+2*a*b*c-a^2-b^2-c^2
theorem projectedArea (a b c : K) : (a^2-1)*(b^2-1)-(a*b-c)^2=gram3 a b c := by unfold gram3; grind only
theorem endpointSymmetry (a b c : K) : gram3 a b c=gram3 c b a := by unfold gram3; grind only
theorem anchorMinimal (b : K) : gram3 1 b b=0 := by unfold gram3; grind only
theorem outputNorm (c s x t g : K) (hc : c^2-s^2=1) (hn : x^2+t^2=1) :
 (c*x)^2+(g*s*x)^2+t^2=1+(1+g^2)*s^2*x^2 := by
 have h : x^2*(c^2-s^2)=x^2 := by rw [hc]; grind only
 grind only
theorem transverseVariance (c s t g : K) :
 ((1+g^2)*s^2)^2*t^2+(1+g^2)*(c^2*s^2+g^2*s^4*t^2)=
 (1+g^2)*s^2*(c^2+(1+2*g^2)*s^2*t^2) := by grind only
#print axioms projectedArea
#print axioms outputNorm
end LQG.SpinFoam.VirtualReggeShellGram

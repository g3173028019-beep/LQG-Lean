import Lean
namespace LQG.SpinFoam.MelonGrowingDefectGram
open Lean.Grind
variable {K : Type} [CommRing K]
/-- Independent formal conjugate slots; physical height h=a⁻². -/
def gram (b B h U v : K) := 1+b*v+B*U+(b*B+h)*U*v
theorem exact_wedge_loss (b B h u U v V : K) :
 gram b B h U u * gram b B h V v - gram b B h U v * gram b B h V u = h*(u-v)*(U-V) := by
  simp only [gram]; grind only
theorem second_order_remainder (b B h U v : K) :
 gram b B h U v - (1+b*v+B*U) = (b*B+h)*U*v := by simp only [gram]; grind only
#print axioms exact_wedge_loss
end LQG.SpinFoam.MelonGrowingDefectGram

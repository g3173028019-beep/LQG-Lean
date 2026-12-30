import Lean
namespace LQG.SpinFoam.MelonDefectCoercivity
open Lean.Grind
variable {K : Type} [CommRing K]
/-- Cleared weighted variance at an arbitrary long slot, not only at the constrained mean. Independent primed entries permit the actual complex Hermitian specialization. -/
theorem reserve (a b x X y Y z Z : K) :
 (a+b)*(a*(x-z)*(X-Z)+b*(y-z)*(Y-Z))=
 a*b*(x-y)*(X-Y)+(a*x+b*y-(a+b)*z)*(a*X+b*Y-(a+b)*Z) := by grind only
#print axioms reserve
end LQG.SpinFoam.MelonDefectCoercivity

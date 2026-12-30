/- Physical outer bracket in QSD VIII is 2√V. These exact divided differences
identify the *second-order* residual of replacing it by V/√v on a true old
volume eigenstate. The two endpoint polynomial identities concern unequal
actual spin labels (k,k+1,k+2,k+3), not an artificial marker. -/
namespace LQG.Geometry.QSDMasterDensityMismatch
open Lean.Grind
variable {R:Type} [CommRing R]
theorem tangent_slack (x b:R) : 2*b*x - x^2 - b^2 = -(x-b)^2 := by grind
theorem germ_difference (x y b:R) :
 b*(2*x-2*y) - (x^2-y^2) = -((x-b)^2-(y-b)^2) := by grind
theorem quarter_diff (x b:R) : (x-b)*(x^3+x^2*b+x*b^2+b^3)=x^4-b^4 := by grind
theorem unequal_heron (m k:R) (hk:k=m+2) :
 (4*(k^2-1)-3*k^2=m*(m+4)) ∧
 ((2*k+2)^2-k^2-3*k^2=8*k+4) ∧
 ((2*k+6)^2-k^2-3*k^2=24*k+36) := by
 rw [hk]; constructor <;> grind
#print axioms tangent_slack
#print axioms germ_difference
#print axioms quarter_diff
#print axioms unequal_heron
end LQG.Geometry.QSDMasterDensityMismatch

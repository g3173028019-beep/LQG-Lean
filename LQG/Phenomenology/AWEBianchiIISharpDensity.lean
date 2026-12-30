import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEBianchiIISharpDensity

/-! Exact scalar inequalities for the original curved density
completion. Infinite matrix/operator and approximate eigenstate
arguments are in the companion note. -/

section Field
variable {R : Type} [Field R]

/-- Squared source rational factor appearing in the estimate of the
first-neighbor curvature term. -/
theorem curvature_ratio_polynomial_gap (v:R) :
    (v+2)^2*(v+1)-v^3=5*v^2+8*v+4 := by grind

/-- Exact completed square after multiplication by the curvature
coefficient, without choosing a square-root convention. -/
theorem curvature_complete_square (C K x y:R) :
    K^2*y^2-C*(2*K*x*y-C*x^2)=(C*x-K*y)^2 := by grind

/-- Identity identifying the coefficient at the maximizing curvature
variable without any division. -/
theorem curvature_maximum_identity (C K x:R) (h:C*x=K) :
    C*(2*K*x-C*x^2)=K^2 := by grind

/-- In source dimensionless Planck coefficient units the original
fourth/fifth terms contribute K²/C=E/(2(1+γ²)). -/
theorem source_curvature_gain (a g d E K C:R)
    (hK:K=2*a*g*E*d)
    (hC:C=8*a^2*g^2*(1+g^2)*E*d^2) :
    2*(1+g^2)*K^2=E*C := by grind

/-- The equality in the previous theorem holds with independent
square root of area parameter and Immirzi parameter. -/
theorem source_curvature_gain_general (a root γ E inv K C:R)
    (hK:K=2*a*root*E*inv)
    (hC:C=8*a^2*root^2*(1+γ^2)*E*inv^2) :
    2*(1+γ^2)*K^2=E*C := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem curvature_ratio_gap_positive (v:R) (hv:0<v) :
    0 < (v+2)^2*(v+1)-v^3 := by
  rw [curvature_ratio_polynomial_gap]
  have hp:=OrderedRing.mul_pos hv hv
  grind

end OrderedField

end LQG.Phenomenology.AWEBianchiIISharpDensity

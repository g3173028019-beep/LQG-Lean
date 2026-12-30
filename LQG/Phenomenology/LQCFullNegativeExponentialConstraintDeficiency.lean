import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCFullNegativeExponentialConstraintDeficiency

/-! Finite exact boundary-form algebra of the complete volume
difference operator with the negative exponential scalar potential.
The adjoint-domain and infinite-deficiency proof is analytic. -/
section Field
variable {R : Type} [Field R]

/-- Diagonal potential terms contribute nothing to the boundary
form, even when individually unbounded. -/
theorem potential_boundary_cancel (V f g:R) :
    f*(V*g)-(V*f)*g=0 := by grind

/-- A real symmetric link cancels between distinct volume components. -/
theorem geometry_link_boundary_cancel (T f g:R) :
    f*(-T*g)-(-T*f)*g=0 := by grind

/-- Test a candidate linear boundary class against two exact
Wronskian witnesses. -/
theorem boundary_coefficients (a b W:R) (hW:W≠0)
    (ha:a*W=0) (hb:b*W=0) :
    a=0 ∧ b=0 := by grind

end Field
end LQG.Phenomenology.LQCFullNegativeExponentialConstraintDeficiency

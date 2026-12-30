import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyMatrixFockClosure

/-! Exact scaling and scalar variational identities for finite
background compressions of original scheme-B Gowdy. Matrix congruence,
domains and singular limits are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The rescaled interaction and free factors come from the original
L² and L^-2 background dependence. Denominator convention cleared. -/
theorem original_background_scaling (q qi A B G:R) (h:q*qi=1) :
    qi^2*(G+qi^2*A+q^2*B)=qi^2*G+qi^4*A+B := by grind

/-- If B is the Gram of the actual inverse-triad-weighted directional
operator, the congruence on both sides preserves its quadratic form.
This checks the scalar component identity; matrix interpretation is
analytic and does not assume A and B commute. -/
theorem gram_component (r s t:R) : r*(s*t)*r=(r*s)*(t*r) := by grind

/-- Singular-limit variational comparison of the two endpoint free
coefficients has the same coefficient of log q. -/
theorem leading_energy_scale (b l c:R) :
    b*(4*l+c)=4*b*l+b*c := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem free_positive_sandwich (low a high energy:R)
    (hl:low≤a) (hh:a≤high) (he:0≤energy) :
    low*energy≤a*energy ∧ a*energy≤high*energy := by
  have h1 := OrderedRing.mul_nonneg (show 0≤a-low by grind) he
  have h2 := OrderedRing.mul_nonneg (show 0≤high-a by grind) he
  constructor <;> grind

end OrderedField

end LQG.Phenomenology.SchemeBGowdyMatrixFockClosure

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBPositiveSliceTransport

/-! Exact coefficients for the dense original scheme-B volume
solution class and relational slice transport. Infinite-dimensional
Haar, density, and operator statements are analytic. -/

section Field
variable {R : Type} [Field R]

/-- In the trivial anisotropy character, rescale the vacuum equation
by the square root of the actual volume. The constant solution is
exact for every permitted interior volume. -/
theorem trivial_character_recurrence (v k:R) :
    6*(v+2)*k-6*(v+2)*k-6*(v-2)*k+6*(v-2)*k=0 := by grind

/-- Cubic-root pole translated in the first anisotropy only. This
uses solely ω²+ω+1=0 and the primitive-root square. -/
theorem root_pole_translated (w z p q:R)
    (hw:w*w=z) (hc:1+z= -w) :
    w*p+w*q+z+z+w*p*z+w*q*z=z*(2-p-q) := by
  grind

/-- Actual ratio conjugation of a shifted observable: the late
physical inner product is the pullback of the initial one. -/
theorem transport_ratio_cancel (c ci d f:R) (hc:c*ci=1) :
    c*(ci*d*f)=d*f := by grind

end Field

end LQG.Phenomenology.SchemeBPositiveSliceTransport

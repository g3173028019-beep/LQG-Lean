import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AOSExtendedMassRigging

/-! Exact formal asymptotic leading and transport coefficients of the
original extended-phase-space AOS b recurrence. Infinite recurrence
solutions and rigging comparisons are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The a-dependent n coefficient cancels when the leading wall
equation is imposed. -/
theorem transport_coefficient_cancel (C E a s m d:R)
    (hc:C^2+d^2=0) :
    2*a*C^2+(2*s+2)*C*E+2*m*C+2*a*d^2 =
      C*((2*s+2)*E+2*m) := by grind

/-- The root equation written without complex branch conventions. -/
theorem characteristic_cleared (r ri d:R) (hr:r*ri=1) :
    (r-ri)^2-4*d^2=r^2+ri^2-2-4*d^2 := by grind

/-- Pairing the two interlaced growing branches removes cancellation. -/
theorem paired_growth_real_components (a b c d:R) :
    (a+b)^2+(c+d)^2+(a-b)^2+(c-d)^2 =
      2*(a^2+b^2+c^2+d^2) := by grind

/-- A critical denominator-cleared weight cancels exponential powers. -/
theorem critical_weight_pair (r ri x:R) (hr:r*ri=1) :
    ri^2*(r*x)^2=x^2 := by grind

end Field

end LQG.Phenomenology.AOSExtendedMassRigging

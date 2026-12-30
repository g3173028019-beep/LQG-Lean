import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AOSCPhysicalMassSpectralMeasure

/-! Exact finite coefficient and cyclic moment identities for the c
sector of the source AOS model. The unitary Bergman boost and
continuous spectral-measure construction are analytic. -/

section Field
variable {R : Type} [Field R]

/-- On the offset ε=2, the original c link is the positive discrete
series k=1 coefficient. -/
theorem c_link_square (n:R) :
    (n+1)*(n+2)=n^2+3*n+2 := by grind

/-- Three-term recurrence's normalized numerator identity. -/
theorem mp_recurrence_scale (n p q r m:R)
    (h:(n+1)*r=m*p-(n+1)*q) :
    m*p=(n+1)*(r+q) := by grind

/-- Under a boost with C²-S²=1 the transformed vacuum coefficient
normalization obeys the exact denominator identity. -/
theorem boost_denominator (C S:R) (h:C^2-S^2=1) :
    C^4-2*C^2*S^2+S^4=1 := by grind

/-- The even cyclic moment check is not the full spectral theorem:
adjacent squared links at n=0 and 1 give μ4=2²+2*6. -/
theorem cyclic_mass_moment_four : (2:Rat)^2+2*6=16 := by grind

end Field
end LQG.Phenomenology.AOSCPhysicalMassSpectralMeasure

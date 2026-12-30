import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQGCriticalPressurePoleRecollapse

/-! Exact finite coefficient checks for real critical-density
pressure-pole recollapse and singular mode transfer. -/
section Field
variable {R : Type} [Field R]

/-- The exact Friedmann factor at ρ=ρ_c−y has the critical zero,
with its next regular coefficient explicit. -/
theorem friedmann_critical_factor (r y:R) :
    (r-y)*(r-(r-y))=r*y-y^2 := by grind

/-- The Raychaudhuri factor has nonzero endpoint unlike the
half-density cancellation. -/
theorem raychaudhuri_critical_factor (r y:R) :
    r-2*(r-y)=2*y-r := by grind

/-- Same-sign symmetric real cusp amplitudes add, rather than
cancel, under the two half-sided Fourier phases. -/
theorem symmetric_cusp_pair (a c s:R) :
    (a*c+a*c)^2+(a*s-a*s)^2=4*a^2*c^2 := by grind

end Field
end LQG.Phenomenology.LQGCriticalPressurePoleRecollapse

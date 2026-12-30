import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWESharpDensityBand

/-! Finite exact coefficient comparisons for the signed density
quadratic form of the original AWE Bianchi I difference stencil.
Legendre spectral bound and angular quasimodes are analytical. -/

section Field
variable {R : Type} [Field R]

/-- On the ε=2 volume lattice the normalized neighboring coefficient
is exactly the squared Legendre recurrence coefficient. -/
theorem volume_to_legendre_numerator (n:R) :
    (2+4*n+2)^2=16*(n+1)^2 := by grind

theorem volume_to_legendre_denominator (n:R) :
    (2+4*n)*(2+4*n+4)=4*(2*n+1)*(2*n+3) := by grind

/-- Central term weights sum exactly to two. -/
theorem central_weights (v:R) :
    (v+2)+(v-2)=2*v := by grind

/-- Six angular translation amplitudes and the exact Legendre radius
give the upper form constant 24. -/
theorem sharp_legendre_bound (n:R) :
    12*n+6*(2*n)=24*n := by grind

/-- Direct sine expansion and v=2 λ_1 λ_2 λ_3 each contribute
a factor four. Keeping p_T²/2 then doubles the generator. -/
theorem normalized_constraint_prefactor (g inv:R) (h:16*inv=1) :
    2*g*inv*8=g := by grind

end Field

end LQG.Phenomenology.AWESharpDensityBand

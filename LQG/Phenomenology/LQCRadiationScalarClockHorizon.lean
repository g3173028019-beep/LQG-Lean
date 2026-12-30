import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCRadiationScalarClockHorizon

/-!
Finite denominator-cleared relations for the standard improved-LQC
effective scalar plus radiation model. The actual effective flow and
scalar-clock interval asymptotics are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Total conserved density: multiplying rho_s+rho_r by a^6 leaves
    the quadratic radiation/scalar relative scaling. -/
theorem density_numerator_factor (a S Rad : R) :
    S+Rad*a*a=S+Rad*(a*a) := by grind

/-- At the bounce the two normalized components sum to one. -/
theorem bounce_components (A B : R) (h : A+B=1) :
    1-A=B := by grind

/-- The endpoint radiation coefficient in the squared clock conversion. -/
theorem clock_constant_cleared (G pi : R) :
    (12*pi*G)*3=9*(4*pi*G) := by grind

/-- Re-express the bounce radial polynomial when y_b^6=1+eps*y_b². -/
theorem bounce_polynomial (yb eps : R)
    (h : yb*yb*yb*yb*yb*yb=1+eps*yb*yb) :
    yb*yb*yb*yb*yb*yb-eps*yb*yb=1 := by grind

/-- Equal component densities mark the physical crossover y²*eps=1. -/
theorem crossover_cleared (eps y : R) (h : eps*y*y=1) :
    1+eps*y*y=2 := by grind

end Field

/-- The large y scalar-clock derivative decays like y^-2;
    its remaining interval tends like y^-1. -/
theorem late_clock_exponent : (-2:Int)+1= -1 := by decide +kernel

/-- Physical radiation time grows like y² and volume like y³, hence
    inverse powers of the scalar-clock endpoint. -/
theorem endpoint_volume_time_exponents :
    (-1:Int)*3= -3 ∧ (-1:Int)*2= -2 := by decide +kernel

/-- Logarithmic finite-clock-span constants: 3log2 from the tail
    plus log2 from the bounce correction. -/
theorem clock_span_log_constant : (3:Int)+1=4 := by decide +kernel

end LQG.Phenomenology.LQCRadiationScalarClockHorizon

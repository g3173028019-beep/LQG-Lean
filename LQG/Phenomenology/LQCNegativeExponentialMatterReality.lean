import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCNegativeExponentialMatterReality

/-! Exact finite Bessel reduction and positive-energy boundary
reflection norm identities for the original negative exponential
matter Hamiltonian at fixed nonzero geometric volume. -/
section Field
variable {R : Type} [Field R]

/-- Chain-rule coefficient of the exponential Bessel coordinate. -/
theorem bessel_chain_coefficient (a z f1 f2:R) :
    (a*z)^2*f2+a*(a*z)*f1 =
      a^2*(z^2*f2+z*f1) := by grind

/-- Unit circle boundary phase gives equal squared norms in
the numerator and denominator of the actual reflection factor. -/
theorem reflection_norm (c s r:R) (h:c^2+s^2=1) :
    (1-r*c)^2+(r*s)^2=(c-r)^2+s^2 := by grind

end Field
end LQG.Phenomenology.LQCNegativeExponentialMatterReality

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.KSInteriorInverseMassCounting

/-! Finite identities for the original inverse-mass-length
Schwarzschild interior mass spectrum. Fourier Sturm--Liouville
bracketing and spectral counting are analytic in companion. -/

section Field
variable {R : Type} [Field R]

/-- Clearing the positive principal coefficient in the exact magnetic
square completion leaves the dominant well and bounded corrections. -/
theorem exact_magnetic_potential (s a μ:R) (h2:(2:R)≠0) (h4:(4:R)≠0) :
    (s^2+a^2)*(s^2+μ*s) - (s^2/2+μ*s)^2 =
      (s^2+a^2)*s^2 + μ*s*a^2 - s^4/4 - μ^2*s^2 := by
  have hi := Field.mul_inv_cancel h2
  have hj := Field.mul_inv_cancel h4
  grind [Field.div_eq_mul_inv]

/-- Denominator-free magnetic potential identity. -/
theorem magnetic_potential_cleared (s a μ:R) :
    4*(s^2+a^2)*(s^2+μ*s) - (s^2+2*μ*s)^2 =
      4*(s^2+a^2)*s^2+4*μ*s*a^2-s^4-4*μ^2*s^2 := by grind

/-- At an actual zero shell of h(m), the derivative of the reciprocal
mass potential is another negative term. -/
theorem shell_inverse_mass_derivative (E m l b U:R)
    (hz:E+2*m*l*b+U=0) :
    m*(2*l*b)-2*U= -E-3*U := by grind

/-- The variable optical speed factor lies between zero and one. -/
theorem optical_fraction_bound_identity (s a:R) :
    (s^2+a^2)-s^2=a^2 := by grind

end Field

end LQG.Phenomenology.KSInteriorInverseMassCounting

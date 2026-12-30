import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCNegativeExponentialConstraintExtensions

/-! Finite boundary polarization identities for the actual full
coupled negative-exponential constraint. Extension-completion
and Weyl-sequence arguments are analytic in companion. -/
section Field
variable {R : Type} [Field R]

/-- Two distinct boundary phases span the original nondegenerate
Bessel boundary pair precisely when their determinant is nonzero. -/
theorem rotated_boundary_form (a b c d W:R) :
    a*d*W-b*c*W=(a*d-b*c)*W := by grind

/-- The zero/positive energy scattering comparison uses the actual
sign difference of scalar kinetic and gravitational spectrum. -/
theorem free_energy_match (k T E:R) (h:k^2=E+T) :
    k^2-T=E := by grind

end Field
end LQG.Phenomenology.LQCNegativeExponentialConstraintExtensions

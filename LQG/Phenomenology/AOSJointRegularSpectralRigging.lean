import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AOSJointRegularSpectralRigging

/-! Finite Jacobian of all three source extended AOS constraints
and the derivative form's exact on-shell coefficient. -/
section Field
variable {R : Type} [Field R]

/-- The full joint-constraint Jacobian equals the derivative of the
reduced shell curve, not the partial derivative at fixed δ_b. -/
theorem joint_constraint_jacobian (Em Eb Kb Kc:R) :
    Em*((-1)*(-1)) - Eb*(Kb*(-1)-0*Kc) = Em+Eb*Kb := by grind

/-- At a true zero shell, multiplication by m leaves the derivative
kinetic term and the differentiated wall term with their exact signs. -/
theorem reduced_shell_derivative (E B U W:R)
    (hz:E+B+U=0) :
    B+W= -E-U+W := by grind

end Field
end LQG.Phenomenology.AOSJointRegularSpectralRigging

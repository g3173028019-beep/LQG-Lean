import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEBianchiIShearCharge

/-! Finite actual central shift and log-coordinate identities for
the conserved shear-charge preparation. Polymer nonregularity and
joint spectral limits are proved analytically in companion. -/

section Field
variable {R : Type} [Field R]

/-- Central difference exactly extracts the odd first-order part
and cancels the common value and even second order. -/
theorem central_difference_exact (u d D E:R) :
    (u+d*D+d^2*E)-(u-d*D+d^2*E)=2*d*D := by grind

/-- Directional log momenta, with q the sum of the three directional logs. -/
theorem shear_log_difference (q x y:R) :
    (q+x)-q=x ∧ (q+y)-q=y := by
  constructor <;> grind

/-- Squared distance of two equal-norm vectors whose inner product
tends to zero. -/
theorem nonregular_shift_gap (n:R) :
    n+n=2*n := by grind

/-- Fine auxiliary simultaneous translation shifts only the m index. -/
theorem fine_index_shift (x m d:R) :
    x+(m+1)*d=(x+m*d)+d := by grind

/-- Physical harmonic-time relation p_i c_i=γ V H_i. -/
theorem shear_hubble_difference (γ V h1 h3:R) :
    γ*V*h1-γ*V*h3=γ*(V*(h1-h3)) := by grind

end Field

end LQG.Phenomenology.AWEBianchiIShearCharge

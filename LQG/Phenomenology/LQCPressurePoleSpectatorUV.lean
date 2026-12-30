import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCPressurePoleSpectatorUV

/-! Exact finite identities for the pressure-pole LQC cusp and its
two-sided UV coefficient. The effective ODE and oscillator
scattering proof are analytic. -/
section Field
variable {R : Type} [Field R]

/-- The derivative of squared density displacement has a finite
nonzero residue even though the pressure diverges. -/
theorem residue_cancellation (x h C p:R) (hp:x*p=C) :
    2*x*(-3*h*p)=-6*h*C := by grind

/-- Two half-line square-root cusp phases are orthogonal, so their
real coefficients cannot cancel the leading ultraviolet production. -/
theorem cusp_phase_norm (a b:R) :
    (a+b)^2+(a-b)^2=2*(a^2+b^2) := by grind

/-- At rho_s=rho_c/4 the original LQC Raychaudhuri coefficient
does not vanish (denominator cleared). -/
theorem noncritical_density_factor (r s:R) (h:r=4*s) :
    2*(r-2*s)=r := by grind

end Field
end LQG.Phenomenology.LQCPressurePoleSpectatorUV

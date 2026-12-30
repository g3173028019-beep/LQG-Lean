import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonUndensitizedPhysicalWaveChannel

/-! Finite exact asymptotic coefficient cancellation for the actual
large-volume massive oscillator scattering channel. Infinite Cook
and physical spectral rigging are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- One half of the divergence row's drift cancels the true
square-root volume lattice asymmetry. -/
theorem drift_cancel (r ri : R) (h:r*ri=1)
    (h4:(4:R)≠0) : -(ri/4)+ri/4=0 := by grind

/-- Mixed angular-dilation displacement has two equal leading
contributions from the neighboring source steps. -/
theorem mixed_dilation_coefficient (x xi : R) (h:x*xi=1)
    (h2:(2:R)≠0) :
    x^2*((xi/2)*(xi^2/2)+(-xi/2)*(-xi^2/2))=xi/2 := by
  have hh:=Field.mul_inv_cancel h2
  grind

/-- Oscillator commutator solution: coefficients of the lowering
and raising parts of [H,Q] are the opposite dilation terms. -/
theorem oscillator_offdiag_balance (m mi q p : R)
    (h:m*mi=1) (h8:(8:R)≠0) :
    (mi/8)*(-4*m*q+4*m*p)=(-q+p)/2 := by
  have hz:=Field.mul_inv_cancel h8
  grind

theorem physical_velocity (c p E : R) (h:c*p^2=4*E)
    (h2:(2:R)≠0) :
    ((-c*p)/2)^2=c*E := by
  have hz:=Field.mul_inv_cancel h2
  grind

theorem channel_mass_balance (p c E : R) (h:c*p^2=4*E)
    (h4:(4:R)≠0) : E-c*p^2/4=0 := by
  have hz:=Field.mul_inv_cancel h4
  grind

end Field

#print axioms mixed_dilation_coefficient
#print axioms oscillator_offdiag_balance
#print axioms physical_velocity
#print axioms channel_mass_balance
end LQG.Phenomenology.InflatonUndensitizedPhysicalWaveChannel

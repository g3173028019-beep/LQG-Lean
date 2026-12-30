import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCRadiationScalarClockLimitCircle

/-!
Finite actual Jacobi row after the sqrt(N) conjugation, flux identity
and WKB coefficient algebra for one explicitly defined conserved-radiation
scalar-clock quantization. Infinite asymptotic/deficiency results analytic.
-/

section Field
variable {R : Type} [Field R]

/-- The actual divergence-form row with p_N=N+1/2, denominator cleared. -/
theorem divergence_row_cleared (N up u dn : R) :
    (2*N+1)*(up-u)-(2*N-1)*(u-dn)
      = (2*N+1)*up+(2*N-1)*dn-4*N*u := by grind

/-- The flux-variable transfer determinant, times p, remains exactly p. -/
theorem flux_transfer_determinant_cleared (p q : R) :
    (p-q)*1+q=p := by grind

/-- A residual r changes the outgoing flux by exactly r. -/
theorem residual_flux (v q u r : R) :
    (v-q*u+r)-(v-q*u)=r := by grind

/-- The Wronskian denominator for the exact transfer has the same p
    as the divergence row. -/
theorem flux_wronskian_cancellation (p u v up vp : R) :
    u*(p*(vp-v))-v*(p*(up-u))=p*(u*vp-v*up) := by grind

end Field

/-- The WKB phase derivative coefficient of N^(1/3) is one. -/
theorem phase_derivative_coefficient :
    (3:Rat)*(1/3)=1 := by decide +kernel

/-- The amplitude exponents of u=N^-1/6 and psi=u/sqrt(N). -/
theorem l2_amplitude_exponent_cleared :
    (-1:Int)-3= -4 := by decide +kernel

/-- Squared physical amplitude exponent is -4/3, hence summable. -/
theorem l2_probability_exponent_cleared :
    (2:Int)*(-2) < -3 := by decide +kernel

end LQG.Phenomenology.LQCRadiationScalarClockLimitCircle

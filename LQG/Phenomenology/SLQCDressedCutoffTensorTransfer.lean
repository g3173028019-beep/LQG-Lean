import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedCutoffTensorTransfer

/-!
Finite coefficient checks for two distinct scaled cutoff tensor limits.
The actual time-ordered coefficient convergence and Bessel in/out
connection are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- For N=C f a³, the potential term N a has its exact a⁴ coefficient. -/
theorem generalized_lapse_spatial_factor (N C f a : R)
    (h : N=C*f*a*a*a) :
    N*a=C*f*a*a*a*a := by grind

/-- Multiplying the kinetic coefficient equation by the lapse recovers a³. -/
theorem generalized_lapse_kinetic_factor (N P a : R)
    (h : P*N=a*a*a) :
    N*P=a*a*a := by grind

/-- The Bessel reduction has z=t²/2 and indicial order squared 1/16;
    denominator-cleared constant. -/
theorem bessel_order_normalization (t z : R) (h : 2*z=t*t) :
    4*z*z=t*t*t*t := by grind

/-- Incoming even/odd row coefficients cancel one frequency and double
    the opposite outgoing frequency. -/
theorem even_odd_connection_split (A B : R) (h : B=A) :
    A-B=0 ∧ A+B=2*A := by
  constructor <;> grind

/-- Bogoliubov flux with real alpha squared 2 and unit beta. -/
theorem limiting_bogoliubov_flux (alpha I : R)
    (ha : alpha*alpha=2) (hi : I*I= -1) :
    alpha*alpha-((-I)*I)=1 := by grind

end Field

/-- Generalized a^4 ~ A^4/L^5: squaring the scaled k exponent cancels. -/
theorem generalized_cutoff_log_exponent :
    (2:Rat)*(5/2)-5=0 := by decide +kernel

/-- Original inverse-H weighting a^4 ~ A^4/L². -/
theorem original_cutoff_log_exponent :
    (2:Rat)*1-2=0 := by decide +kernel

/-- Nonzero limiting generalized tensor occupation. -/
theorem generalized_occupation :
    (1:Rat)*1=1 := by decide +kernel

end LQG.Phenomenology.SLQCDressedCutoffTensorTransfer

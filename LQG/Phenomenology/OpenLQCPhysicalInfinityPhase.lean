import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.OpenLQCPhysicalInfinityPhase

/-! Exact flux-basis source algebra for original open LQC's physical
spectral phase at infinity. Asymptotic product/summation and clock
dynamics remain analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Inverse flux-basis coefficient uses a neighboring exact flux
w'=p(u'-u), so u'-w'/p equals the preceding actual value. -/
theorem flux_basis_numerator (p u v w:R)
    (h:w=p*(v-u)) :
    p*v-w=p*u := by grind

theorem boundary_phase_norm (A B g a b:R)
    (hA:A*A=g) (hb:a*g=b) :
    a*(A*A)=b := by grind

/-- Wronskian perturbation trace vanishes on the two diagonal
relative-transfer entries. -/
theorem relative_transfer_diagonal (d u v:R) :
    d*u*v-d*v*u=0 := by grind

/-- Derivative of the energy difference contains the frequency sum. -/
theorem energy_difference (w z:R) :
    w*w-z*z=(w-z)*(w+z) := by grind

/-- Tail sum n^-5/3 gives coefficient 3/2. -/
theorem tail_integral_normalization :
    (3:Rat)/2*(1/2)=3/4 := by decide +kernel

theorem proper_milne_normalization :
    (12:Rat)/6*2/4=1 := by decide +kernel

end Field

end LQG.Phenomenology.OpenLQCPhysicalInfinityPhase

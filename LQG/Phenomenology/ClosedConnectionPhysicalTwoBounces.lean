import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedConnectionPhysicalTwoBounces

/-! Original k=1 connection prescription: finite exact turning
density and leading branch-splitting algebra. The projected physical
wavepacket construction and true clock-unitary approximation are analytic. -/

section Field
variable {R : Type} [Field R]

theorem two_bounce_density_difference (D gamma:R) :
    ((1+D)^2+gamma*gamma*D*D)-
      ((1-D)^2+gamma*gamma*D*D)=4*D := by grind

theorem turning_constraint_expansion (a n D e:R)
    (he:e*e=1) :
    a*n*n*((e-D)^2) =
      a*n*n*(1-2*e*D+D*D) := by grind

theorem phase_hessian_at_sine_extremum (a n D e:R)
    (he:e*e=1) :
    a*n*n*(e-D)*(-e) =
      -a*n*n*(1-e*D) := by grind

/-- Frequency-to-linearized squared-frequency generator remainder. -/
theorem clock_linearization_cleared (w x:R) :
    2*w*x-(x*x+w*w)= -(x-w)^2 := by grind

theorem two_parabolic_preparation_difference (a T D:R) :
    (D+a*T*T/2)-(-D+a*T*T/2)=2*D := by grind

end Field

end LQG.Phenomenology.ClosedConnectionPhysicalTwoBounces

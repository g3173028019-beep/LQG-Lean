import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedAdaptiveRepair

/-!
Finite quotient algebra for the fixed-cutoff scaling obstruction and
clock-adaptive alternative. The actual quantum moving-front distribution,
mean limits and ratio error bounds are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Smooth bounded cutoff and weighted fourth power have a common
    denominator after centering by the adaptive scale. -/
theorem normalized_weight_ratio (D J z4 den : R)
    (hd : D*den=1) (hj : J*den=z4) :
    J=D*z4 := by grind

/-- Exact subtraction for the corrected projected kinetic ratio,
    with h0 represented by p times m = 1. -/
theorem projected_kinetic_error_numerator (d plusErr minusErr a b p m : R)
    (ha : a=p*(d+plusErr)) (hb : b=m*(d+minusErr)) :
    p*b-m*a=p*m*(minusErr-plusErr) := by grind

/-- Exact potential ratio subtraction before denominators are estimated. -/
theorem projected_potential_error_numerator (d j plusErr potErr : R) :
    d*(j+potErr)-j*(d+plusErr)=d*potErr-j*plusErr := by grind

/-- The adaptive literal lapse has a bounded nonzero cutoff factor,
    rather than the rare-tail denominator tending to zero. -/
theorem adaptive_lapse_coefficient (C D a N : R)
    (h : N=C*D*a*a*a) :
    N*a=C*D*a*a*a*a := by grind

end Field

/-- Fixed-cutoff denominator ≥c s^-6 implies at most s^(6/4) scale. -/
theorem fixed_polynomial_scale_exponent : (6:Rat)/4=3/2 := by decide +kernel

/-- Three powers of adaptive e^(s/3) scale produce e^s proper-time
    growth, and the resulting scale power is one third. -/
theorem adaptive_stiff_scaling : (3:Rat)*(1/3)=1 := by decide +kernel

end LQG.Phenomenology.SLQCDressedAdaptiveRepair

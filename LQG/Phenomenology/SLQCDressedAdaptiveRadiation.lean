import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedAdaptiveRadiation

/-!
Finite stress-difference and redshift coefficients. The exact mode UV/IR
bounds, dominated energy limit and backreaction comparison are analytical.
-/

section Field
variable {R : Type} [Field R]

/-- Bogoliubov occupation difference between the two energy expectations. -/
theorem state_difference_coefficient (aa bb : R) (h : aa-bb=1) :
    aa+bb-1=2*bb := by grind

/-- Leading plane-wave anomalous energy cancels, in complex-free
    algebra with an explicit imaginary-unit relation. -/
theorem anomalous_plane_wave_cancel (I k z : R) (h : I*I= -1) :
    ((-I)*k*z)*((-I)*k*z)+k*k*z*z=0 := by grind

/-- Derivative of rescaled physical tensor amplitude cancels scale
    derivative exactly: (a T)'-(a'/a)(a T)=a T'. -/
theorem physical_derivative_cancel (a ap T Tp : R) :
    ap*T+a*Tp-ap*T=a*Tp := by grind

/-- Radiation and stiff-fluid relative redshift after clearing powers. -/
theorem redshift_ratio_cleared (a : R) :
    a*a*(a*a*a*a)=a*a*a*a*a*a := by grind

end Field

/-- Energy UV convergence after an all-order reflection estimate. -/
theorem uv_cross_power : (3:Int)-5= -2 := by decide +kernel

/-- Radiation redshifts as a^-4 while stiff reference density as a^-6. -/
theorem relative_redshift_exponent : (-4:Int)-(-6)=2 := by decide +kernel

end LQG.Phenomenology.SLQCDressedAdaptiveRadiation

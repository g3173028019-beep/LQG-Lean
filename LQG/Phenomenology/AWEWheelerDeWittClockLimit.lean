import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEWheelerDeWittClockLimit

/-! Exact finite original AWE stencil Taylor coefficients. The actual
operator convergence, varying Hilbert spaces and WDW spectral analysis
are in the accompanying analytic note. -/

section Field
variable {R : Type} [Field R]

/-- The six drift vectors of the forward stencil, with a common volume
shift, minus the six zero-volume-shift vectors. -/
theorem original_first_moment (q x y:R) :
    2*(2*q+x+y)+2*(2*q+x)+2*(2*q+y) -
      ((x-y)+x+(-x+y)+(-x)+(-y)+y) =
    12*q+4*x+4*y := by grind

/-- Twice the quadratic Taylor moment, using exactly the ordered
six shifts in the original AWE positive-octant constraint. -/
theorem original_second_moment (q x y:R) :
    2*(2*q+x+y)^2+2*(2*q+x)^2+2*(2*q+y)^2 -
      (2*(x-y)^2+2*x^2+2*y^2) =
    24*q^2+16*q*x+16*q*y+8*x*y := by grind

/-- Exact cancellation between the drift at second order in the log
shifts and the coefficients (v±2), in the rescaled wave function. -/
theorem symmetric_weighted_drift_cancel (t a b:R) :
    (1+t)*(t*a+t^2*(-a+b))+
    (1-t)*(-t*a+t^2*(-a+b)) = 2*t^2*b := by grind

/-- The real principal symbol in the three original directional logs,
rewritten in q=σ1+σ2+σ3, x=σ1, y=σ2. -/
theorem directional_log_symbol (q x y:R) :
    (q+x)*(q+y)+(q+x)*q+(q+y)*q =
      3*q^2+2*q*x+2*q*y+x*y := by grind

theorem physical_prefactor (g q x y:R) :
    4*g*(12*q^2+8*q*x+8*q*y+4*x*y) =
      16*g*(3*q^2+2*q*x+2*q*y+x*y) := by grind

end Field

end LQG.Phenomenology.AWEWheelerDeWittClockLimit

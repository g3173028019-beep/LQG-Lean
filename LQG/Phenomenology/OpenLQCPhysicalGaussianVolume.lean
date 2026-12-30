import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.OpenLQCPhysicalGaussianVolume

/-! Finite coefficient/comparison leaves for actual Gaussian physical
spectral states of original open LQC. The uniform WKB coefficient
bounds and entire Fourier functions are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Leading WKB coefficients are linear under superposition. -/
theorem leading_coefficient_linearity (a b c d x y:R) :
    x*(a+c)+y*(b+d)=(x*a+y*b)+(x*c+y*d) := by grind

/-- Exact phase-interference algebra. -/
theorem phase_square (a b c d:R) :
    (a+c)^2+(b+d)^2 =
      a*a+b*b+c*c+d*d+2*(a*c+b*d) := by grind

/-- If the leading amplitudes cancel, the next coefficient alone
determines the upper tail; this is applied componentwise. -/
theorem cancelled_leading (A B x y:R) (h:A+B=0) :
    (A+x)+(B+y)=x+y := by grind

theorem polynomial_exponent_bound_arithmetic :
    (7:Rat)/4+1=11/4 := by decide +kernel

theorem finite_moment_after_cancellation :
    (5:Rat)/3+4/3=3 := by decide +kernel

end Field

end LQG.Phenomenology.OpenLQCPhysicalGaussianVolume

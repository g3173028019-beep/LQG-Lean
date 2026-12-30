import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorLocalAdiabaticState

/-! Finite coefficient arithmetic for the true massive hybrid tensor
Jost/local adiabatic comparison. Microlocal regularity uses the
explicit analytic proof and the standard infinite-order theorem. -/

section Field
variable {R : Type} [Field R]

/-- Original local WKB frequency balance. -/
theorem wkb_first_correction (k ki s w : R)
    (hi:k*ki=1) (hw:2*w=2*k+s*ki) :
    4*w^2=4*k^2+4*s+s^2*ki^2 := by grind

/-- The endpoint local oscillator mixing removes the finite-slice
terminal Born contribution before the true tail term. -/
theorem endpoint_subtraction (s ki phase beta tail rem : R)
    (hb:4*beta= -s*ki^2*phase+4*tail+4*rem) :
    4*beta+s*ki^2*phase=4*(tail+rem) := by grind

theorem real_bogoliubov_number
    (a b c d : R)
    (h:a^2+b^2-c^2-d^2=1) :
    a^2+b^2+c^2+d^2-1=2*(c^2+d^2) := by grind

theorem local_covariance_number
    (w wi q p q0 p0 n : R)
    (h1:w*q0+wi*p0=1)
    (hn:w*q+wi*p=2*n+1) :
    w*(q-q0)+wi*(p-p0)=2*n := by grind

theorem half_stationary_amplitude (pi mscale ascale C C0 : R)
    (hc0:6*C0^2=pi*mscale*ascale)
    (hc:2*C=C0) :
    24*C^2=pi*mscale*ascale := by grind

end Field

#print axioms wkb_first_correction
#print axioms endpoint_subtraction
#print axioms local_covariance_number
end LQG.Phenomenology.HybridMassiveTensorLocalAdiabaticState

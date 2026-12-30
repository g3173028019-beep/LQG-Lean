import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonZeroShellJointClockResolution

/-! Original undensitized massive wave-channel finite shell/clock
resolution. Actual uniform Cook and reference packet estimates
are analytic in the accompanying note. -/

section Field
variable {R : Type} [Field R]

/-- True source dispersion and its zero-shell speed. -/
theorem velocity_square_offset
    (c E Ek p v : R)
    (he:4*E=4*Ek-c*p^2)
    (hv:2*v= -c*p) :
    4*(v^2-c*Ek)= -4*c*E := by grind

theorem velocity_difference_factor
    (c E Ek v v0 : R)
    (hv:v^2=c*(Ek-E))
    (h0:v0^2=c*Ek) :
    (v-v0)*(v+v0)= -c*E := by grind

/-- Weyl/Heisenberg reference clock drift is exactly linear. -/
theorem reference_clock_deviation
    (x p c tau ti v0 : R)
    (hi:tau*ti=1) :
    (x-c*p*tau/2)*ti-v0=x*ti-(c*p/2+v0) := by
  grind

theorem reference_clock_deviation_no_division
    (x p c tau ti v0 drift : R)
    (hi:tau*ti=1)
    (hd:2*drift=c*p) :
    2*((x-drift*tau)*ti-v0)=2*x*ti-c*p-2*v0 := by grind

/-- Nonstationary integration by parts differentiation of the
quadratic reference phase: the derivative's growth is exactly
linear in clock time. -/
theorem quadratic_phase_difference (p q x c tau : R) :
    (4*p*x+c*p^2*tau)-(4*q*x+c*q^2*tau) =
       (p-q)*(4*x+c*(p+q)*tau) := by grind

theorem finite_shell_filter_normalization
    (eps ei amp v : R)
    (he:eps*ei=1) (ha:amp^2=ei) :
    eps*(amp*v)^2=v^2 := by grind

theorem normalized_probability_difference
    (a b eps : R) (h:a-b=eps) :
    a^2-b^2=eps*(a+b) := by grind

theorem current_cell_shift
    (x xn tau ti e : R)
    (hi:tau*ti=1) (he:xn-x=e) :
    xn*ti-x*ti=e*ti := by grind

end Field

#print axioms velocity_square_offset
#print axioms velocity_difference_factor
#print axioms reference_clock_deviation_no_division
#print axioms finite_shell_filter_normalization
end LQG.Phenomenology.InflatonZeroShellJointClockResolution

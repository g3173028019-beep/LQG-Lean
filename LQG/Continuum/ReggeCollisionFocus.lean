import Init.Grind
/-! Algebra for two exact polarized vacuum characteristic data sets:
the individual incoming clock/energy data agree, while their futures
are separable by curvature. See the analytic companion argument. -/
namespace LQG.Continuum.ReggeCollisionFocus
open Std Lean.Grind
variable {R : Type} [CommRing R]
/-- W=z²+(t²-1)/2 solves t(W_tt-W_zz)+W_t=0. -/
theorem regular_wave (t : R) : t*(1-2)+t=0 := by grind
/-- Λ*=t⁴/4+2t²z²-1/4, after the logarithm and 2W are separated. -/
theorem lapse_pair (t z : R) :
    t*(t^2+(2*z)^2)=t^3+4*t*z^2 ∧ 2*t*t*(2*z)=4*t^2*z := by
  constructor <;> grind
theorem equal_incoming_focusing (x : R) : (-x)^2=x^2 := by grind
theorem nonflat_incoming_tide :
    (2 + (-1-2*(-3/4))*(-2) : Rat)=1 := by decide +kernel
def kasnerTerm (p : Rat) : Rat := p^2*(p-1)^2
theorem central_kretschmann :
    4*(kasnerTerm (-1/3)+2*kasnerTerm (2/3)+
       2*((-1/3)^2)*(2/3)^2+(2/3)^4) = 64/27 := by decide +kernel
theorem proper_time_power : ((64/27)*(3/4)^4 : Rat)=3/4 := by decide +kernel
#print axioms regular_wave
#print axioms nonflat_incoming_tide
#print axioms central_kretschmann
end LQG.Continuum.ReggeCollisionFocus

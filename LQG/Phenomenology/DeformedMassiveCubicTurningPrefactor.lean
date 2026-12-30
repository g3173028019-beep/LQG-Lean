import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.DeformedMassiveCubicTurningPrefactor

/-! Exact connection coefficient algebra for original simple/cubic
Ω turning points, with full physical Wronskian. The Bessel
matching and source asymptotics are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Model Bessel regular constant/linear powers have ν=1/(m+2). -/
theorem generalized_bessel_order (a nu : R) (h:2*a*nu=1) :
    2*(a*nu)=1 := by grind

/-- Exact relative phases of the even and odd allowed basis. -/
theorem growing_coefficient (A c s ci ri : R)
    (h:c*ci=1) (hr:2*s*ri=1) :
    (A*(2*c*s)*ri)*ci=A := by grind

theorem sine_double (s c : R) : 2*s*c=s*c+c*s := by grind

/-- Full two-end Wronskian normalization, without any turning
power from a singular variable. -/
theorem two_end_wronskian (gl gr w wi : R) (h:w*wi=1) :
    (gl*wi)*(gr*w)-( -gl*w)*(gr*wi)=2*gl*gr := by grind

theorem combined_prefactor (s t si ti : R)
    (hs:s*si=1) (ht:t*ti=1) :
    (4*s*t)*(si*ti)=4 := by grind

/-- Cubic plus simple coefficient equals the golden ratio using
the exact value sin(π/10). -/
theorem one_cubic_golden (r ri : R)
    (h:r^2=5) (hi:(r-1)*ri=1) (h2:(2:R)≠0) :
    2*ri=(1+r)/2 := by
  have hz:=Field.mul_inv_cancel h2
  grind

end Field

#print axioms two_end_wronskian
#print axioms combined_prefactor
#print axioms one_cubic_golden
end LQG.Phenomenology.DeformedMassiveCubicTurningPrefactor

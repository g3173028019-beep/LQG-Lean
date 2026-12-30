import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCHalfDensityPoleUVMitigation

/-! Exact finite cancellation identities at the LQC maximum-Hubble
density. Effective cusp expansion and adiabatic high-frequency mode
proof are analytic in companion. -/
section Field
variable {R : Type} [Field R]

/-- At rho_s=rho_c/2 the Raychaudhuri factor has precisely the
opposite density displacement; the pressure residue survives finite. -/
theorem half_density_cancellation (r s x p C:R)
    (hr:r=2*s) (hp:x*p=C) :
    (r-2*(s+x))*p = -2*C := by grind

/-- Constant finite part of the pole of the source rational power
equation of state, after denominator clearing. -/
theorem residue_linear_factor (a:R) :
    2*(2*a-1)-(a-2)=3*a := by grind

end Field
end LQG.Phenomenology.LQCHalfDensityPoleUVMitigation

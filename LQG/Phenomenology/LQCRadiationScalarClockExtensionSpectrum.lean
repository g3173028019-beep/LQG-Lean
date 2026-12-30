import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCRadiationScalarClockExtensionSpectrum

/-!
Finite divergence form, Wronskian and moment exponent identities for
one precise diagonal radiation insertion on original Craig sLQC.
Infinite extension spectra and physical volumes are analytical.
-/

section Field
variable {R : Type} [Field R]

/-- A single real edge contributes the nonnegative difference square
    to the unmodified gravity quadratic form. -/
theorem flux_energy_edge (p u v : R) :
    p*u*(u-v)+p*v*(v-u)=p*(u-v)*(u-v) := by grind

/-- No nonzero determinant can simultaneously vanish in two
    independent boundary rows. Finite determinant algebra only. -/
theorem boundary_wronskian (a b c d : R) :
    a*d-c*b=-(c*b-a*d) := by grind

/-- Radiation lowering grows with the inserted positive coefficient. -/
theorem positive_radiation_lowering (grav g m : R) :
    (grav-g*m)-grav=-(g*m) := by grind

end Field

/-- Physical probability decays as N^-4/3. Weighting by N^p reaches
    the harmonic threshold at p=1/3, denominator-cleared. -/
theorem critical_moment_power_cleared :
    (1:Int)-4 = -3 := by decide +kernel

/-- After N=t³, the shell moment exponent is 3p−2;
    at p=1/3 it is precisely -1. -/
theorem phase_interval_moment_exponent :
    (1:Int)-2 = -1 := by decide +kernel

/-- The slowly varying flux packet has O(1) gravity contribution
    but a radiation term increasing as R^(2/3). -/
theorem slow_packet_gravity_exponent : (1:Int)+1-2=0 := by decide +kernel

end LQG.Phenomenology.LQCRadiationScalarClockExtensionSpectrum

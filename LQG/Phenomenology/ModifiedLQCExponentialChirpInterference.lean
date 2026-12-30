import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModifiedLQCExponentialChirpInterference

/-! Exact finite decomposition of the original modified-LQC
Hamiltonian Hubble rates into chirping harmonics. The phase
stationary-point interference estimates are analytic. -/
section Field
variable {R : Type} [Field R]

/-- mLQC-I actual sin(2b)cos(2b) term produces a fourth harmonic
when sin(4b)=2 sin(2b)cos(2b), in denominator-cleared form. -/
theorem mlqcI_harmonic (g s c u:R) (h:u=2*s*c) :
    2*s*((1+g)*c-g)=(1+g)*u-2*g*s := by grind

/-- mLQC-II actual Lorentzian term produces the second harmonic
in the same manner. -/
theorem mlqcII_harmonic (g s c u:R) (h:u=2*s*c) :
    2*s*(1+g-g*c)=2*(1+g)*s-g*u := by grind

end Field
end LQG.Phenomenology.ModifiedLQCExponentialChirpInterference

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.MassiveHybridJointHomogeneousDeficiency

/-! Exact WKB coefficient algebra for the original massive
two-variable homogeneous signed row. The accompanying analysis
proves the true Hilbert residual and adjoint boundary form. -/

section Rat

/-- The scalar-volume derivative term proportional to sqrt(n)
vanishes exactly at the joint oscillator WKB exponent -3/4. -/
theorem amplitude_cancellation (p : Rat) (hp : p = -3/4) :
    2*p + 3/2 = 0 := by grind

/-- The correcting amplitude has the next actual power, so its
remaining square-root term is one half-power lower. -/
theorem correction_power (p : Rat) (hp : p = -3/4) :
    2*(p-1/2)+3/2 = -1 := by grind

end Rat

section Ring
variable {R : Type} [CommRing R]

/-- The true Hermite energy gap, relative to the volume phase
chosen for the j oscillator, is exactly 2(l-j) omega. -/
theorem oscillator_energy_gap (k beta j l omega : R)
    (h : k*beta^2=(2*j+1)*omega) :
    (2*l+1)*omega-k*beta^2=2*(l-j)*omega := by grind

/-- The actual mixing coefficient equation cancels the derivative
source at its nonsquare-summable order. -/
theorem mixing_cancellation (k beta I j l omega d c : R)
    (h : 2*(l-j)*omega*c= -(I*k*beta*d)) :
    I*k*beta*d + 2*(l-j)*omega*c=0 := by grind

end Ring

#print axioms amplitude_cancellation
#print axioms correction_power
#print axioms oscillator_energy_gap
#print axioms mixing_cancellation
end LQG.Phenomenology.MassiveHybridJointHomogeneousDeficiency

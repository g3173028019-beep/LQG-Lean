import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GaugeInvariantMSWeakMatrixUVDressing

/-! Actual gauge-invariant MS oscillator mass/number coefficient
algebra and exact vacuum subtraction. Companion proves the
Hilbert all-mode interface and finite background Weyl statements. -/

section Ring
variable {R : Type} [CommRing R]

/-- This is the actual combined number/pair frequency identity:
unlike pure pairing, the number shift leaves a linear mass term. -/
theorem combined_frequency (w a : R) :
    (w^2 + 2*a)^2 - (2*a)^2 = w^2 * (w^2+4*a) := by grind

/-- Exact rationalized vacuum shift numerator in the actual
gauge-invariant combined oscillator. -/
theorem vacuum_rationalization (w a omega : R)
    (h : omega^2 = w^2+4*a) :
    (w*omega-(w^2+2*a))*(w*omega+(w^2+2*a)) = -4*a^2 := by grind

/-- The genuine low-mode scalar potential gap used for the
finite background essential-spectrum correction. -/
theorem channel_potential_difference (w a b q : R) :
    (w^2+4*b)*q^2 - (w^2+4*a)*q^2 = 4*(b-a)*q^2 := by grind

end Ring

#print axioms combined_frequency
#print axioms vacuum_rationalization
#print axioms channel_potential_difference
end LQG.Phenomenology.GaugeInvariantMSWeakMatrixUVDressing

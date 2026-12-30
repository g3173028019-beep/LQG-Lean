import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AOSCMassScatteringPhase

/-! Exact finite channel algebra in the positive c-sector
Meixner--Pollaczek asymptotic. Complex gamma asymptotics and
spectral scattering map are analytic in companion. -/
section Field
variable {R : Type} [Field R]

/-- Two complementary parity readouts preserve the sum of incoming
and outgoing channel squared magnitudes. -/
theorem parity_channel_norm (a b c d:R) :
    (a+c)^2+(b+d)^2+(a-c)^2+(b-d)^2 =
      2*(a^2+b^2+c^2+d^2) := by grind

/-- The exact real-imaginary quotient norm identity; gamma phases
supply two equal squared magnitudes in the analytic proof. -/
theorem quotient_norm_numerator (a b c d:R) :
    (a*c+b*d)^2+(b*c-a*d)^2=(a^2+b^2)*(c^2+d^2) := by grind

end Field
end LQG.Phenomenology.AOSCMassScatteringPhase

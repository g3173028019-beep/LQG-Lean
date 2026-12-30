import Init.Grind
/-! Numerators of the first adiabatic boundary symbol of the true plus
graviton on an expanding original-edge Kasner mesh. -/
namespace LQG.Continuum.ReggeKasnerQuantumEnergy
theorem preferred_real (c d l t r : Rat) (hr : r^2=1-c^2*t^2) :
    2*l*c^3*t^2+2*l*c*r^2-l*c-d=l*c-d := by grind
theorem preferred_imag (c d t r : Rat) (hr : r^2=1-c^2*t^2) :
    -d*t*(2*c^2*t^2+2*r^2-1) = -d*t := by grind
theorem kasner_phase_only (c l t r : Rat) :
    (c*l-c*l)^2*r^2 + c^2*(c*l)^2*t^2=c^4*l^2*t^2 := by grind
theorem nonzero_original_symbol :
    (7/20:Rat)^2*(7/15:Rat)^2*(1/2)/
      (64*(1-(7/20:Rat)^2/2)^3)=960400/3812082759 ∧
    (7/20:Rat)^2*(7/15:Rat)^2/
      (64*(1-(7/20:Rat)^2)^3)=240100/389191959 := by decide +kernel
#print axioms preferred_real
#print axioms nonzero_original_symbol
end LQG.Continuum.ReggeKasnerQuantumEnergy

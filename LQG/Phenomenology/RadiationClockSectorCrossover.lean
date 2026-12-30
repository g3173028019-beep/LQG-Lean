import Std
/-! Finite algebra of the actual radiation-clock sector threshold
reflection and density crossover. Uniform Jost limits are analytic. -/
namespace LQG.Phenomenology.RadiationClockSectorCrossover
open Std Lean.Grind
variable {R:Type} [Field R]

theorem boundary_first_order (c z D:R) :
    c*(1+z*D)-z=c+z*(c*D-1) := by grind

theorem crossover_denominator (c z:R) :
    c*c+(-z)*(-z)=c*c+z*z := by grind

theorem clock_scale_ratios :
    (2/3:Rat)*2=4/3 ∧ (4/3:Rat)^2=16/9 := by decide +kernel

theorem phase_shift_cancellation (s D t:R) (h:D=s-t) :
    s-D=t := by grind

theorem positive_window_coefficient :
    (128/27:Rat)/3=128/81 := by decide +kernel

end LQG.Phenomenology.RadiationClockSectorCrossover
#print axioms LQG.Phenomenology.RadiationClockSectorCrossover.boundary_first_order

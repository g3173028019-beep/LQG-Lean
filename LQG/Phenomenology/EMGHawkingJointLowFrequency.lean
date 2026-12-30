import Std

/-! Finite scaling algebra for the actual EMG joint low-frequency
small-mass transmission law and a conditional hard-cutoff integral. -/
namespace LQG.Phenomenology.EMGHawkingJointLowFrequency
open Std Lean.Grind

theorem match_amplitude_squared (wr ui vi : Rat)
    (h : ui=0) (hv : vi=1) (hw : wr=0) :
    ((wr-ui)^2+vi^2)/4=1/4 := by grind

theorem low_frequency_scale (b d eps w z : Rat)
    (he : d*eps=b) (hz : z=eps*w) :
    d*d*z*z=b*b*w*w := by grind

theorem mode_probability_scale (b omega : Rat) :
    (2*b*omega)^2=4*b*b*omega*omega := by grind

theorem hard_cutoff_antiderivative (b m : Rat)
    (h : b=2*m) :
    b^4/48=m^4/3 := by grind

theorem finite_mass_evolution_power (m rate : Rat)
    (h : 3*rate= -(m^4)) :
    -3*rate=m^4 := by grind

end LQG.Phenomenology.EMGHawkingJointLowFrequency
#print axioms LQG.Phenomenology.EMGHawkingJointLowFrequency.hard_cutoff_antiderivative

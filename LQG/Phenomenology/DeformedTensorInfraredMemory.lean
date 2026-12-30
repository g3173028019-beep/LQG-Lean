import Std

/-! Exact finite transfer algebra for the regular massless-bounce
Omega tensor low-frequency memory and endpoint mode matching. -/
namespace LQG.Phenomenology.DeformedTensorInfraredMemory
open Std Lean.Grind

theorem zero_mode_shear (h p Fminus Fplus : Rat) :
    h+p*(Fplus-Fminus)=h-p*Fminus+p*Fplus := by grind

theorem log_coefficient_match (a beta c : Rat)
    (hd : a-beta=1) (hs : a+beta=1+2*c) :
    beta=c ∧ a=1+c := by grind

theorem infrared_memory_constant :
    (2/3:Rat)*(-2)= -4/3 ∧ (2:Rat)*(4/3)=8/3 := by decide +kernel

theorem endpoint_phase_difference (L C D : Rat) :
    (L-C)-(L-D)=D-C := by grind

theorem zero_energy_relative_integral (t a : Rat) :
    -(2*t)*2=-4*t := by grind

end LQG.Phenomenology.DeformedTensorInfraredMemory
#print axioms LQG.Phenomenology.DeformedTensorInfraredMemory.log_coefficient_match

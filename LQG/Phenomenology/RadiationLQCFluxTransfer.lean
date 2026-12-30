import Std
/-! Exact finite flux reformulation for the original radiation-LQC
Jacobi recurrence (not a truncation of its spectrum). Infinite
self-adjointness, asymptotic rotations, and subordinacy are analytical. -/
namespace LQG.Phenomenology.RadiationLQCFluxTransfer
open Std Lean.Grind
variable {R : Type} [Field R]

theorem flux_step (u p r w E:R) :
    u+r*(p-E*w*u)=(1-E*r*w)*u+r*p := by grind

theorem transfer_det_one (r w E:R) :
    (1-E*r*w)*1-r*(-E*w)=1 := by grind

theorem flux_conservation (u v p q r w E:R) :
    (u+r*(p-E*w*u))*(q-E*w*v) -
      (v+r*(q-E*w*v))*(p-E*w*u) = u*q-v*p := by grind

theorem clock_frequency_normalization :
    (4/3:Rat)*(3/4)=1 ∧ (4/3:Rat)^2=16/9 := by decide +kernel

theorem zero_energy_step (u p r:R) :
    (1-0*r)*u+r*p=u+r*p := by grind

end LQG.Phenomenology.RadiationLQCFluxTransfer
#print axioms LQG.Phenomenology.RadiationLQCFluxTransfer.flux_conservation

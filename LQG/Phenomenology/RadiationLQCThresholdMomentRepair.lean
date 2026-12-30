import Std
/-! Finite threshold-charge and tail power identities for the original
radiation-clock LQC moment-domain repair. Infinite domain classification
for finite-support initial data is analytical. -/
namespace LQG.Phenomenology.RadiationLQCThresholdMomentRepair
open Std Lean.Grind

variable {R : Type} [Field R]

theorem first_boundary_cancellation (cb r d0inv d1inv : R) :
    ((1+cb*r)*d0inv)*d1inv-d0inv*((1+cb*r)*d1inv)=0 := by grind

theorem threshold_polynomial_step (a b E : R) :
    (E*a)*b=E*(a*b) := by grind

theorem neumann_threshold (r : Rat) :
    2*((2*r+3)/3)-1=1+4*r/3 := by grind

theorem penalty_threshold (r : Rat) :
    2*((2*r+4)/3)-1=5/3+4*r/3 := by grind

theorem first_cancellation_restores_second :
    (2:Rat)<1+4/3 ∧ (2:Rat)<5/3+4/3 := by decide +kernel

end LQG.Phenomenology.RadiationLQCThresholdMomentRepair
#print axioms LQG.Phenomenology.RadiationLQCThresholdMomentRepair.neumann_threshold

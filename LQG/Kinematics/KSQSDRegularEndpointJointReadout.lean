import LQG.Kinematics.KSQSDRegularTopMomentGuard

/-! Actual composed raw geometry effect inside the genuine
positive physical band. -/
namespace LQG.Kinematics.KSQSDRegularEndpointJointReadout
open Lean.Grind

section
variable {R:Type} [Ring R]
/-- Exact selected-line factor in the compressed same-event
geometry readout. Associativity suffices; no commutation
between the spectral band and the raw effect is needed. -/
theorem raw_line_factor (p j u us js e k:R)
    (h:us*e*u=k) :
    p*j*(u*us)*e*(u*us)*js*p =
       p*j*(u*k*us)*js*p :=by
  rw [show p*j*(u*us)*e*(u*us)*js*p =
       p*j*u*(us*e*u)*us*js*p by simp only [Semiring.mul_assoc]]
  rw [h]
  simp only [Semiring.mul_assoc]

/-- Scalar outcome on that actual selected line factors
through the physical compression. -/
theorem scalar_compression (p j u us js k:R)
    (hu:u*k=k*u) (hj:j*k=k*j) (hp:p*k=k*p):
    p*j*(u*k*us)*js*p = k*(p*j*u*us*js*p) :=by
  rw [hu]
  simp only [←Semiring.mul_assoc]
  rw [Semiring.mul_assoc p j k,hj,←Semiring.mul_assoc p k j,hp]

end

end LQG.Kinematics.KSQSDRegularEndpointJointReadout


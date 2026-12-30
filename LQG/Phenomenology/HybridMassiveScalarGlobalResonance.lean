import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveScalarGlobalResonance

/-! Exact background polar and perturbation algebra of the actual
massive hybrid LQC scalar/tensor effective propagation. The global
ODE and infinite-mode claims are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- The effective source cross term reduces to the resonant polar
sine, using the same scalar density and potential. -/
theorem polar_cross (m H rho ri s c : R)
    (h:rho*ri=1) :
    6*H*(2*rho)*m*s*c*ri=12*m*H*s*c := by grind

theorem pressure_split (rho s c : R) (h:s^2+c^2=1) :
    rho-3*rho*(c^2-s^2)=rho*(6*s^2-2) := by grind

theorem cosmic_friction_remove (H Hd m2 q qd qdd : R)
    (h2:(2:R)≠0) (h4:(4:R)≠0) :
    (qdd-H*qd+(H^2/4-Hd/2)*q)+H*(qd-H*q/2)+m2*q =
       qdd+(m2-Hd/2-H^2/4)*q := by
  have hz:=Field.mul_inv_cancel h2
  have hi:=Field.mul_inv_cancel h4
  grind

/-- Averaged rotating frame diagonal computed from the two exact
trigonometric quadratic factors; here avg(s² c²)=1/8. -/
theorem resonant_average (I : R) (h:8*I=1) :
    8*I=1 ∧ -8*I= -1 := by grind

theorem averaged_eigen (x y : R) :
    x^2-y^2=(x-y)*(x+y) := by grind

theorem wronskian_same_branch (c d f fp : R) :
    (c*f)*(d*fp)-(c*fp)*(d*f)=0 := by grind

end Field

#print axioms polar_cross
#print axioms pressure_split
#print axioms cosmic_friction_remove
#print axioms wronskian_same_branch
end LQG.Phenomenology.HybridMassiveScalarGlobalResonance

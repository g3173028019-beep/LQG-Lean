import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockFiniteGraphRealization

/-!
Finite row algebra for exact zero-energy tail, and endpoint positivity.
The dense domain, detailed asymptotics and self-adjoint extension existence
for the original finite graph are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Original free lower endpoint factors as a sum of the same two shifts. -/
theorem lower_endpoint_factor (a u v w : R) :
    a*(u+w-2*v)+4*a*v=a*(u+w+2*v) := by grind

/-- The original upper-edge recurrence in first-difference variables. -/
theorem zero_energy_difference_update (u v q : R) :
    (2*u-v-q*u)-u=(u-v)-q*u := by grind

/-- Exact determinant of the transfer in variables (psi_n,
    n(psi_n-psi_{n-1})), after clearing its /n factor. -/
theorem scaled_transfer_determinant (n q : R) :
    (1-q)*(n+1)+(n+1)*q=n+1 := by grind

/-- The indicial matrix A=[[0,1],[-g,1]] has polynomial p²-p+g. -/
theorem indicial_polynomial (p g : R) :
    p*(p-1)+g=p*p-p+g := by grind

/-- Complete the square before classifying the upper threshold. -/
theorem indicial_discriminant (p g : R) :
    4*(p*p-p+g)=(2*p-1)*(2*p-1)+4*g-1 := by grind

/-- Exact cancellation in the matrix A's repeated characteristic relation,
    checked entrywise. -/
theorem indicial_matrix_first_row (g : R) :
    (0:R)*0+1*(-g)-0+g=0 ∧ (0:R)*1+1*1-1=0 := by
  constructor <;> grind

/-- A scalar zero-gradient eigenconfiguration is a shared C eigenvalue. -/
theorem identical_gradient_zero (l0 l1 : R) (h : l1=l0) :
    l1-l0=0 := by grind

end Field

/-- A concrete dimensionless macroscopic example lies above critical g=1/4. -/
theorem supercritical_example :
    (100:Rat)*100/(1/4*2*2)>1/4 := by decide +kernel

/-- At the lower endpoint, complex-free scalar row norm identity. -/
theorem lower_endpoint_norm_identity (x y : Rat) :
    (x+y)*(x+y)=x*x+2*x*y+y*y := by grind

end LQG.Phenomenology.GOPScalarClockFiniteGraphRealization

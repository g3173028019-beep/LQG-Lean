import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModifiedLQCPressurePoleCancellation

/-! Original mLQC-I/II effective Hamiltonian pressure-pole
cancellation polynomials in their respective holonomy coordinates. -/
section Field
variable {R : Type} [Field R]

theorem mlqcI_stationary_factor (A x:R) :
    (1-2*x)*(1-2*A*x)-4*A*x*(1-x) =
      1-(2+6*A)*x+8*A*x^2 := by grind

theorem mlqcII_stationary_factor (g x:R) :
    (1-2*x)*(1+2*g*x)+4*g*x*(1-x) =
      1+(6*g-2)*x-8*g*x^2 := by grind

/-- Distinct phase-space roots of the first prescription cannot
give the same cancellation density when A=1+γ²>1. -/
theorem mlqcI_density_split (A x y:R)
    (h:4*A*(x+y)=1+3*A) :
    4*(y*(1-A*y)-x*(1-A*x)) =
      -3*(A-1)*(y-x) := by grind

/-- The second mLQC-I stationary point enters the positive-density
branch at precisely A=6/5, with denominators cleared. -/
theorem mlqcI_outer_sign (A u:R) (h:A*u=1) :
    A*(1-(2+6*A)*u+8*A*u^2)=6-5*A := by grind

end Field
end LQG.Phenomenology.ModifiedLQCPressurePoleCancellation

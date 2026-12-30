import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEBianchiIIQuantumWall

/-! Finite exact symbols for the original quantum Bianchi II
Wheeler--DeWitt wall limit. Operator and Bessel scattering arguments
are in the analytic companion. -/

section Field
variable {R : Type} [Field R]

/-- Canonical flat log-coordinate quadratic symbol in the wall
coordinate z=-q+2x+2y. -/
theorem diagonal_wall_symbol (z x y:R) :
    3*(-z)^2+2*(-z)*(2*z+x)+2*(-z)*(2*z+y)+
      (2*z+x)*(2*z+y) = -z^2+x*y := by grind

/-- Original inverse-triad first-neighbor shift derivative. -/
theorem curvature_first_order_shift (t u du:R) :
    (1-t)*(u+t*du)-(1+t)*(u-t*du)=2*t*(du-u) := by grind

/-- Exponent k=(-2,4,4) of the original connection factor. The
quadratic directional metric sends k to (2,0,0). -/
theorem wall_exponent_dual_q : (3*(-2)+4+4:Int)=2 := by decide +kernel

theorem wall_exponent_dual_xy : (2*(-2)+4:Int)=0 := by decide +kernel

theorem wall_exponent_norm : (3*(-2)^2+2*(-2)*4+2*(-2)*4+4*4:Int)= -4 := by
  decide +kernel

/-- The connection phase removes precisely the spin connection
part of the wall; the Immirzi curvature term remains. -/
theorem remaining_wall_coefficient (b γ u:R) :
    4*b^2*(1+γ^2)*u^2-4*b^2*u^2 =
      4*b^2*γ^2*u^2 := by grind

/-- Bessel normalization: d/dz=2u d/du then the spectral equation
reduces to modified Bessel order i p/2. -/
theorem bessel_wall_cleared (u f df ddf p:R) :
    -4*(u^2*ddf+u*df)+4*u^2*f-p^2*f =
      -4*u^2*ddf-4*u*df+(4*u^2-p^2)*f := by grind

end Field

end LQG.Phenomenology.AWEBianchiIIQuantumWall

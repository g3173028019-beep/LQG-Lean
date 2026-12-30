import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorGlobalUV

/-! Exact source normalization and tail stationary-phase coefficient
algebra for the massive hybrid tensor wave. Oscillatory integrals
and all-mode Fock conclusions are analytic. -/

section Field
variable {R : Type} [Field R]

theorem tensor_polar_mass (rho c s : R) (_h:c^2+s^2=1) :
    rho-3*rho*(c^2-s^2)=rho*(1-3*(c^2-s^2)) := by grind

theorem massive_tail_constant (G pi rhoFactor a : R)
    (h:6*pi*G*rhoFactor=1) (h3:(3:R)≠0) (h9:(9:R)≠0) :
    (4*pi*G/3)*rhoFactor*a^2=2*a^2/9 := by
  have hi:=Field.mul_inv_cancel h3
  have hj:=Field.mul_inv_cancel h9
  grind

/-- The stationary-phase amplitude square encodes the exact
normalization of the original source cosine term. -/
theorem stationary_amplitude_square (m a k ki H z : R)
    (_hk:k*ki=1) (h2:(2:R)≠0) (h3:(3:R)≠0)
    (h9:(9:R)≠0) :
    ((3/2)*(2/9)*m*a^3*ki)^2*z =
      (m*a^3*ki/3)^2*z := by
  have hz:=Field.mul_inv_cancel h2
  have hh:=Field.mul_inv_cancel h3
  have hi:=Field.mul_inv_cancel h9
  grind

theorem born_factor (k ki I : R) (h:k*ki=1) (h2:(2:R)≠0) :
    k*(ki*I/2)=I/2 := by grind

theorem power_sum_coefficient (x y : R) :
    (x+y)^2=x^2+2*x*y+y^2 := by grind

end Field

#print axioms tensor_polar_mass
#print axioms massive_tail_constant
#print axioms stationary_amplitude_square
#print axioms born_factor
end LQG.Phenomenology.HybridMassiveTensorGlobalUV

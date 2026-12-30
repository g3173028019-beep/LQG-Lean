import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.MassiveBounceReducedSymplecticChart

/-! Exact finite coefficients of the original effective homogeneous
constraint, reduced bounce data, and regular matter-turn chart.
The degenerate-section transition is analytic in the associated note. -/

section Field
variable {R : Type} [Field R]

/-- Constraint derivatives on the high-density bounce section. -/
theorem bounce_energy_circle (rho v m phi p s c : R)
    (h:s^2+c^2=1)
    (hp:p^2=2*rho*v^2*c^2)
    (hphi:m^2*phi^2=2*rho*s^2) :
    p^2+v^2*m^2*phi^2=2*rho*v^2 := by grind

/-- The actual bounce Liouville form has coefficient cos²θ. -/
theorem bounce_pullback_determinant (dphi dpdv rho mi c b : R)
    (hp:dphi=b*mi*c) (hv:dpdv=b*c)
    (hb:b^2=2*rho) :
    dphi*dpdv=2*rho*mi*c^2 := by grind

theorem cubic_density_primitive (M Mi eps tau : R)
    (hi:M*Mi=1) :
    (eps+M*tau)^3-eps^3
       = M*tau*(3*eps^2+3*eps*M*tau+M^2*tau^2) := by grind

theorem at_turn_cubic (M Mi eps tau : R)
    (hi:M*Mi=1) (ht:tau= -eps*Mi) :
    2*Mi*((eps+M*tau)^3-eps^3)= -2*Mi*eps^3 := by grind

theorem at_turn_quartic (M Mi eps tau : R)
    (hi:M*Mi=1) (ht:tau= -eps*Mi) :
    Mi^2*((eps+M*tau)^4-eps^4)-4*Mi*eps^3*tau
      = 3*Mi^2*eps^4 := by grind

/-- The cubic chart's leading Jacobian agrees exactly with the
canonical matter pullback, using the original critical density. -/
theorem symplectic_coeff_match
    (M m gamma lambda G pi rho : R)
    (hM:3*M=2*m*gamma*lambda)
    (hr:8*pi*G*rho*gamma^2*lambda^2=3)
    (h3:(3:R)≠0) :
    (4*pi*G*gamma)*(M*lambda)*(2*rho)=2*m := by
  have hm : 3*((4*pi*G*gamma)*(M*lambda)*(2*rho)) =
      (8*pi*G*rho*gamma^2*lambda^2)*(2*m) := by grind
  have hi := Field.mul_inv_cancel h3
  grind

end Field

#print axioms bounce_pullback_determinant
#print axioms at_turn_cubic
#print axioms at_turn_quartic
#print axioms symplectic_coeff_match
end LQG.Phenomenology.MassiveBounceReducedSymplecticChart

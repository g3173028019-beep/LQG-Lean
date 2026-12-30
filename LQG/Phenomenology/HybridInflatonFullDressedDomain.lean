import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullDressedDomain

/-! Exact quadratic cancellations and local graph identities for
the actual uncompressed longitudinal dressed UV domain. Analytic
commutator propagation and infinite sum are in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Linear high-frequency squeeze parameter cancels the leading pair
coefficient with the free term, not merely its vacuum expectation. -/
theorem leading_pair_cancel (a w wi : R)
    (h:w*wi=1) :
    a*wi-w*(a*wi^2)=0 := by grind

/-- Tangent-squeeze identity for the background-valued energy
subtraction, prior to taking higher Taylor terms. -/
theorem vacuum_quadratic_cancel (a w wi : R) (h:w*wi=1) :
    w*(a*wi^2)^2-2*a*wi*(a*wi^2)+a^2*wi^3=0 := by grind

theorem number_second_order (a w wi : R) (h:w*wi=1) :
    w*(1+2*(a*wi^2)^2)-4*a*wi*(a*wi^2)
      =w-2*a^2*wi^3 := by grind

/-- Onsite scalar quadratic graph comparison changes relatively
only with the actual neighboring volume scaling. -/
theorem onsite_volume_scale (V ratio p q mass : R) :
    3*p^2+mass^2*(V*ratio)^2*q^2
      -(3*p^2+mass^2*V^2*q^2) =
       mass^2*V^2*(ratio^2-1)*q^2 := by grind

theorem graph_commutator_row (a Q Qnext Qinv : R)
    (h:Qnext*Qinv=1) :
    a*(Qnext-Q)*Qinv=a-a*Q*Qinv := by grind

theorem inverse_congruence (m mi a : R) (h:m*mi=1) :
    m*(mi*a*mi)^2*m=a*mi^2*a := by grind

end Field

#print axioms leading_pair_cancel
#print axioms vacuum_quadratic_cancel
#print axioms number_second_order
#print axioms onsite_volume_scale
#print axioms inverse_congruence
end LQG.Phenomenology.HybridInflatonFullDressedDomain

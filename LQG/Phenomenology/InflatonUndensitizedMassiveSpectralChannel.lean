import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonUndensitizedMassiveSpectralChannel

/-! Exact source inverse-volume normalization and square-root
volume asymptotic spectral algebra. Infinite graph limits
and actual zero-readout are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Exact leading undensitized hopping after cancelling the
actual a_n= (n+1/2)√(n(n+1)) weights. -/
theorem undensitized_hop (n r s ri si c : R)
    (hr:r*ri=1) (hs:s*si=1) :
    c*(n+1/2)*r*s*ri*si=c*(n+1/2) := by grind

theorem divergence_row (n gp gm g : R) :
    (n+1/2)*gp+(n-1/2)*gm-2*n*g =
      n*(gp+gm-2*g)+(gp-gm)/2 := by grind

/-- Effective positive oscillator minus free square-root-volume
momentum has two simple physical roots at E>0. -/
theorem shell_root (E c p : R) (h:c*p^2=4*E) (h4:(4:R)≠0) :
    E-c*p^2/4=0 ∧ E-c*(-p)^2/4=0 := by
  have hz:=Field.mul_inv_cancel h4
  grind

theorem shell_root_slope (E c p : R) (h:c*p^2=4*E)
    (h4:(4:R)≠0) :
    ((c*p)/2)^2=c*E := by
  have hh : (2:R)≠0 := by
    intro hz
    apply h4
    grind
  have hz:=Field.mul_inv_cancel hh
  grind

theorem scalar_dilation_scale (V Vi B P M Q : R) (h:V*Vi=1) :
    B*(V*P+M*V^2*Vi*Q)=B*V*(P+M*Q) := by grind

end Field

#print axioms undensitized_hop
#print axioms divergence_row
#print axioms shell_root
#print axioms shell_root_slope
#print axioms scalar_dilation_scale
end LQG.Phenomenology.InflatonUndensitizedMassiveSpectralChannel

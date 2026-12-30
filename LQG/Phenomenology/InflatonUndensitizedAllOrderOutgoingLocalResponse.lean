import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonUndensitizedAllOrderOutgoingLocalResponse

/-! Exact finite inverse-order source homological equations; the true
lattice row, propagation and local Green response are analytical. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem oscillator_gap_inverse
    (Hgap invGap residual correction : R)
    (hi:Hgap*invGap=1) (hc:correction= -invGap*residual) :
    residual+Hgap*correction=0 := by grind

theorem diagonal_transport_inverse
    (c j p ic ij ip residual A : R)
    (hc:c*ic=1) (hj:j*ij=1) (hp:p*ip=1)
    (hA:A=2*ic*ij*residual*ip) :
    residual-c*j*A*p/2=0 := by grind

theorem weight_commutator_coefficients
    (c j xInv A p first second : R)
    (h1:first= -j*xInv) (h2:second=j*(j+1)*xInv^2) :
    c*(second*A+2*first*A*p)/4
      = c*j*(j+1)*xInv^2*A/4-c*j*xInv*A*p/2 := by grind

theorem successive_diagonal_offdiag_cancellation
    (diag off mixed c j p ic ij ip gap ig A B : R)
    (hc:c*ic=1) (hj:j*ij=1) (hp:p*ip=1)
    (hg:gap*ig=1)
    (hA:A=2*ic*ij*diag*ip)
    (hB:B= -ig*(off+mixed*A)) :
    diag+off-c*j*A*p/2+mixed*A+gap*B=0 := by grind

end Field

section Operator
variable {R : Type} [Ring R]

theorem actual_first_defect_telescopes
    (C J I E : R) (h:E=C*I-I*J) :
    C*C*I-I*J*J=C*E+E*J := by
  rw [h]; grind

theorem actual_third_power_telescopes
    (C J I E : R) (h:E=C*I-I*J) :
    C*C*C*I-I*J*J*J=C*C*E+C*E*J+E*J*J := by
  rw [h]; grind

end Operator

section Weight

theorem after_source_graph_power (N l : Int) :
    -N-1+2*l= -(N+1-2*l) := by omega

theorem adequate_modifier_order (N M q : Nat)
    (h:N≥M+2*q+1) (l:Nat) (hl:l≤q) :
    ((N:Int)+1-2*l)≥(M:Int)+2 := by omega

end Weight

#print axioms diagonal_transport_inverse
#print axioms successive_diagonal_offdiag_cancellation
#print axioms actual_third_power_telescopes
end LQG.Phenomenology.InflatonUndensitizedAllOrderOutgoingLocalResponse

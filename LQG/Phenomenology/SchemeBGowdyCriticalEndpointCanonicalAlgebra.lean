import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyCriticalEndpointCanonicalAlgebra

/-! Exact critical Bessel endpoint symplectic change and covariance
coefficients, for the actual coupled physical continuum clock.
The all-mode Weyl and invariant state proof is analytical. -/

section Field
variable {R : Type} [Field R]

/-- det one endpoint quadrature transformation, formulated with
sqrt(x) and its inverse. -/
theorem endpoint_symplectic_det
    (s si d l : R) (hi:s*si=1) (hd:2*d=si) :
    (si+l*d)*s-(-l*s)*(-d)=1 := by grind

theorem endpoint_inverse
    (q p s si d l A B : R)
    (hi:s*si=1) (hd:2*d=si)
    (hb:B=s*p-d*q) (ha:A=si*q-l*B) :
    q=s*(A+l*B) ∧ s*p=B+d*s*(A+l*B) := by grind

/-- Critical endpoint normalized pure Gaussian covariance. -/
theorem endpoint_covariance_det
    (pi piInv L aa bb ab : R)
    (hi:pi*piInv=1)
    (ha:4*aa=pi+4*L^2*piInv)
    (hb:bb=piInv) (hc:ab=L*piInv) :
    4*(aa*bb-ab^2)=1 := by grind

theorem vacuum_overlap_covariance
    (a b c det : R) (hc:4*(a*b-c^2)=1)
    (hd:4*det=(2*a+1)*(2*b+1)-4*c^2) :
    4*det=2+2*(a+b) := by grind

theorem complex_coefficient_symplectic
    (ar ai br bi : R)
    (h:2*(ar*bi-ai*br)= -1) :
    2*(ai*br-ar*bi)=1 := by grind

end Field

#print axioms endpoint_symplectic_det
#print axioms endpoint_inverse
#print axioms endpoint_covariance_det
end LQG.Phenomenology.SchemeBGowdyCriticalEndpointCanonicalAlgebra

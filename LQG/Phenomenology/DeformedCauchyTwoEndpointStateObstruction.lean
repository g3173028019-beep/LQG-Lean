import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.DeformedCauchyTwoEndpointStateObstruction

/-! Finite arithmetic for a true scalar/tensor normalized canonical
transfer. The rigorous local-algebra state obstruction, overlap and
uncertainty theorem are analytic in the associated note. -/

section Field
variable {R : Type} [Field R]

theorem normalized_matrix_sigma
    (sigma si c s : R) (hi:sigma*si=1)
    (hc:2*c=sigma+si) (hs:2*s=sigma-si) :
    4*(c^2-s^2)=4 := by grind

theorem joint_quadrature_weight
    (sigma si : R) (hi:sigma*si=1) :
    (1+sigma^2)*(1+si^2)=(sigma+si)^2 := by grind

theorem weighted_variance_discriminant (a b x y : R) :
    (a*x+b*y)^2-4*a*b*x*y=(a*x-b*y)^2 := by grind

/-- The stated minimizer's covariance saturates the uncertainty
determinant; the two endpoint occupation traces coincide. -/
theorem midpoint_squeeze
    (sigma si x y : R) (hi:sigma*si=1)
    (hx:2*x=si) (hy:2*y=sigma) :
    4*x*y=1 ∧
    2*(sigma^2*x+si^2*y)=sigma+si ∧
    2*(x+y)=sigma+si := by grind

theorem midpoint_equal_energy
    (sigma si c x y : R)
    (hi:sigma*si=1) (hc:2*c=sigma+si)
    (hx:2*x=si) (hy:2*y=sigma) :
    2*(x+y-1)=2*(c-1) ∧
    2*(sigma^2*x+si^2*y-1)=2*(c-1) := by grind

theorem Gaussian_overlap_squared
    (sigma si norm2 c : R) (hi:sigma*si=1)
    (hc:2*c=sigma+si)
    (hn:norm2*(1+sigma^2)=2*sigma) :
    2*sigma*(norm2*c-1)=0 := by grind

/-- For two unit-vector projectors their two-dimensional restriction
has trace two and determinant 1−c², with eigenvalues 1±c. -/
theorem projector_characteristic
    (c s lambda : R) (h:c^2+s^2=1) :
    (lambda-(1+c^2))*(lambda-s^2)-(c*s)^2
       = (lambda-1-c)*(lambda-1+c) := by grind

end Field

#print axioms joint_quadrature_weight
#print axioms midpoint_squeeze
#print axioms Gaussian_overlap_squared
#print axioms projector_characteristic
end LQG.Phenomenology.DeformedCauchyTwoEndpointStateObstruction

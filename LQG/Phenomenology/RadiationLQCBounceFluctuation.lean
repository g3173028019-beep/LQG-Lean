import Std
/-! Algebra underlying bounded relational volume/holonomy fluctuation
covariance at an actual radiation-LQC semiclassical bounce. The
Gaussian norm and covariance limits are analytical. -/
namespace LQG.Phenomenology.RadiationLQCBounceFluctuation
open Std Lean.Grind
variable {R : Type} [Field R]

theorem covariance_det_symplectic
    (a b c x y z w : R) :
    (x*x*a+2*x*y*b+y*y*c)*(z*z*a+2*z*w*b+w*w*c) -
      (x*z*a+(x*w+y*z)*b+y*w*c)^2 =
      (x*w-y*z)^2*(a*c-b*b) := by grind

theorem determinant_one_covariance
    (a b c : R) (h : a*c-b*b=(1:R)/4) :
    a*c=(1:R)/4+b*b := by grind

theorem normalized_tradeoff (a b c : Rat) (h:a*c-b*b=1/4) :
    a*c/4=1/16+b*b/4 := by grind

theorem fourth_order_sqrt_remainder (z g : R) :
    16*g^5*(z-g)-8*g^4*(z*z-g*g)+2*g^2*(z*z-g*g)^2-(z*z-g*g)^3
      = -(z-g)^4*(z*z+4*z*g+5*g*g) := by grind

end LQG.Phenomenology.RadiationLQCBounceFluctuation
#print axioms LQG.Phenomenology.RadiationLQCBounceFluctuation.determinant_one_covariance

import Std
/-! Exact field-generic scalar/radiation-clock Weyl density numerator
and boundary cancellation algebra. All infinite spectral limiting
absorption and physical threshold estimates are in the paired note. -/
namespace LQG.Phenomenology.RadiationLQCWeylDensity
open Std Lean.Grind
variable {R:Type} [Field R]

theorem boundary_imaginary_numerator (a b c d h:R) :
    b*(h*a-c)-a*(h*b-d)=a*d-b*c := by grind

theorem scaled_transfer (r w z u p:R) :
    u+z*r*(p-z*w*u)=(1-z*z*r*w)*u+z*r*p := by grind

theorem scaled_flux_det (r w z:R) :
    (1-z*z*r*w)*1-(z*r)*(-z*w)=1 := by grind

theorem clock_k_threshold_coefficients :
    (32/9:Rat)/(4/3)=8/3 ∧
    (32/9:Rat)*(4/3)=128/27 := by decide +kernel

end LQG.Phenomenology.RadiationLQCWeylDensity
#print axioms LQG.Phenomenology.RadiationLQCWeylDensity.boundary_imaginary_numerator

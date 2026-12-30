import Std
/-! Finite coefficient algebra for actual near-zero radiation-clock
site scaling and a distinct positive physical-slice density ordering.
The Weyl measure and logarithmic moment bounds are analytical. -/
namespace LQG.Phenomenology.RadiationLQCSoftSiteDensity
open Std Lean.Grind
variable {R:Type} [Field R]

theorem backward_site_transfer (u p r z w:R) :
    p+z*z*w*(u-r*p)=p+z*z*w*u-z*z*w*r*p := by grind

theorem physical_density_square_factor :
    (3/2:Rat)*(1/3)^2=1/6 := by decide +kernel

theorem soft_site_scaling (q w:Rat) :
    (q*w)*(q*w)=q*q*w*w := by grind

theorem log_coefficient :
    (2:Rat)*(2/3)=4/3 := by decide +kernel

end LQG.Phenomenology.RadiationLQCSoftSiteDensity
#print axioms LQG.Phenomenology.RadiationLQCSoftSiteDensity.backward_site_transfer

import Std
/-! Exact threshold-to-volume normalization algebra for original
radiation-clock LQC evolved minimum-volume states. The infinite
resolvent kernel and moment domain results are analytical. -/
namespace LQG.Phenomenology.RadiationLQCVolumeMomentDomain
open Std Lean.Grind
variable {R : Type} [Field R]

theorem green_boundary_source (u p w E cb : R) :
    cb*u-p-E*w*u=cb*u-(p+E*w*u) := by grind

theorem regular_flux (u p r w E : R) :
    u+r*(p-E*w*u)=(1-r*w*E)*u+r*p := by grind

theorem neumann_tail_constant :
    (2:Rat)/(3/4)^2=32/9 := by decide +kernel

theorem dirichlet_tail_constant :
    (4:Rat)/(3/4)^3=256/27 := by decide +kernel

theorem neumann_volume_power : (2:Rat)*1-1=1 := by decide +kernel
theorem dirichlet_volume_power : (2:Rat)*(4/3)-1=5/3 := by decide +kernel

end LQG.Phenomenology.RadiationLQCVolumeMomentDomain
#print axioms LQG.Phenomenology.RadiationLQCVolumeMomentDomain.green_boundary_source

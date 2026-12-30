import Std
/-! Exact algebra for the original dust-clock LQC hyperbolic
Jacobi spectrum and positive-energy volume-domain obstruction.
The spectral transform and analytic continuation are analytical. -/
namespace LQG.Phenomenology.DustClockPositiveEnergyVolumeObstruction
open Std Lean.Grind
variable {R : Type} [Field R]

theorem angular_generating_denominator (c s z w : R) :
    s*((1-c*z)*(1-c*w)-s*s*z*w)+
      c*(s*z*(1-c*w)+s*w*(1-c*z)) =
      s*(1-(c*c+s*s)*z*w) := by grind

theorem angular_generating_unit (c s z w : R) (h : c*c+s*s=1) :
    s*((1-c*z)*(1-c*w)-s*s*z*w)+
      c*(s*z*(1-c*w)+s*w*(1-c*z)) =
      s*(1-z*w) := by
  rw [angular_generating_denominator,h]; grind

theorem actual_diagonal_normalization : (4:Rat)/2=2 := by decide +kernel

theorem recurrence_diagonal (a c x u : R) (h:a= -2*c) :
    (2*x)*u-a*u=2*(x+c)*u := by rw [h]; grind

theorem analytic_strip_exponent (p a : Rat) (h:2*a<p) :
    -p-1+2*a < -1 := by grind

end LQG.Phenomenology.DustClockPositiveEnergyVolumeObstruction
#print axioms LQG.Phenomenology.DustClockPositiveEnergyVolumeObstruction.angular_generating_denominator

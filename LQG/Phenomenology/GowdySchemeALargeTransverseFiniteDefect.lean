import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GowdySchemeALargeTransverseFiniteDefect

/-! Clearing denominators in the exact complex-site rescaling.
The companion confines the failure of large-S positive slope to
a finite genuine volume/Fock block; it does not remove this defect. -/
section Ring
variable {R : Type} [CommRing R]

/-- Low rows divided by z²: imaginary numerator of
(H+y-iε)/z², where z=u+iv. -/
theorem low_imaginary_numerator (u v h y eps i : R) (hi : i*i= -1) :
    (h+y-i*eps)*(u-i*v)^2 =
      (h+y)*(u^2-v^2)-2*eps*u*v
        +i*(-2*u*v*(h+y)-eps*(u^2-v^2)) := by grind

/-- High rows retain the actual z division. -/
theorem high_imaginary_numerator (u v h y eps d i : R)
    (hi : i*i= -1) :
    (h+y-i*eps)*(u-i*v)+(u+i*v)*(u*u+v*v)*d =
      (h+y)*u-eps*v+u*(u*u+v*v)*d
        +i*(-v*(h+y)-eps*u+v*(u*u+v*v)*d) := by grind

/-- Analytic correction vanishes at the chosen real center. -/
theorem defect_center (s0 c p : R) : c*(s0-s0)*p=0 := by grind

end Ring

#print axioms low_imaginary_numerator
#print axioms high_imaginary_numerator
end LQG.Phenomenology.GowdySchemeALargeTransverseFiniteDefect

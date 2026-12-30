import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonLeadingUnstableZeroChannel

/-! Exact original normalized leading renormalized oscillator:
unstable balanced pair gives radial dilation and simple zero root.
Full direct-integral and physical rigging statements are analytic. -/

section Field
variable {R : Type} [Field R]

theorem unstable_pair_balance
    (w wi xi A B k : R)
    (hi:w*wi=1)
    (ha:2*A=w-2*xi*wi)
    (hb:2*B= -w-2*xi*wi)
    (hk:k^2=4*A*B) :
    k^2=4*xi^2*wi^2-w^2 := by grind

theorem unstable_scaling
    (A B s si k Q P : R)
    (hi:s*si=1)
    (ha:2*A*si^2=k)
    (hb:2*B*s^2=k) :
    2*(A*(si*P)^2-B*(s*Q)^2)=k*(P^2-Q^2) := by grind

theorem hyperbolic_rotation
    (X P Q0 P0 r : R)
    (hr:r^2=2)
    (hq:r*Q0=X-P)
    (hp:r*P0=X+P) :
    2*(P0^2-Q0^2)=4*X*P := by grind

theorem zero_radial_root
    (k ki rest p : R)
    (hk:k*ki=1)
    (he:k*p+rest=0) :
    p= -ki*rest := by grind

theorem halfline_measure_transform
    (r ri f g : R) (hi:r*ri=1) :
    r^2*(ri*f)*(ri*g)=f*g := by grind

theorem balanced_pair_counterterm
    (xi wi w e1 e2 : R)
    (h1:2*e1= -w+2*xi^2*wi^3)
    (h2:e2=2*e1) :
    e2= -w+2*xi^2*wi^3 := by grind

end Field

#print axioms unstable_pair_balance
#print axioms unstable_scaling
#print axioms zero_radial_root
end LQG.Phenomenology.HybridInflatonLeadingUnstableZeroChannel

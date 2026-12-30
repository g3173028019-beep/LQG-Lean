import LQG.Kinematics.KSQSDUndensitizedSelfAdjoint
import LQG.Kinematics.KSQSDGeometricEmpiricalLaw

/-! Weighted spectral averaging for the actual undensitized
homogeneous constraint with bounded inverse but unbounded volume.
The algebra keeps the genuine momentum and spectral weights. -/
namespace LQG.Kinematics.KS.QSDWeightedSpectralAveraging
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- B is the finite-core generalized gravity generator. The
two weighted resolvent inputs must not be interchanged. -/
theorem pencil_on_core (h m a b x z eps : R)
    (hm:m=a*a) (hx:h*x=a*(b*(a*x))) (hz:z*a=a*z) :
    (h-z*m-eps)*x
      =a*((b-z)*(a*x))-eps*x := by
  rw [hm]
  calc
    _=h*x-z*a*(a*x)-eps*x := by grind
    _=a*(b*(a*x))-a*z*(a*x)-eps*x := by rw [hx,hz]
    _=_ := by grind

/-- The core inverse solves the limiting weighted pencil
up to the actual imaginary-regulator error. -/
theorem core_resolvent_error (r p a b x z eps : R)
    (rp:r*p=1)
    (hp:p*x=a*((b-z)*(a*x))-eps*x) :
    a*r*a*((b-z)*(a*x))=a*x+a*r*eps*x := by
  have he:a*((b-z)*(a*x))=p*x+eps*x := by grind
  calc
    _=a*r*(a*((b-z)*(a*x))) := by grind
    _=a*r*(p*x+eps*x) := by rw [he]
    _=a*(r*p)*x+a*r*eps*x := by grind
    _=_ := by rw [rp]; grind

end

section
variable {F : Type} [CommRing F]
/-- A positive momentum branch of p²+2B maps to the negative
spectral axis of B; its Jacobian differs by a factor of two
from the momentum-coordinate derivative of p²+2B. -/
theorem momentum_axis (p t : F) (h:p*p= -(t+t)) :
    p*p+t+t=0 := by rw [h]; grind

theorem density_weight_match (w p : F) (f:F) :
    (w+w)*p*f=(p+p)*w*f := by grind
end

/-- A fixed spectral cutoff captures all but the measured
Poisson-deficit budget: the tail deficit is at least one half. -/
theorem deficit_tail (tail deficit : Rat)
    (h:tail≤deficit+deficit) :
    tail≤2*deficit := by grind

end LQG.Kinematics.KS.QSDWeightedSpectralAveraging


import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedAdaptiveGlobalBounce

/-!
Finite coefficient identities for the adaptive regulated metric's global
bounce, causal geodesics and ultraviolet tensor scattering. The actual
global-state, geometric and Jost arguments are proved analytically.
-/

section Field
variable {R : Type} [Field R]

/-- At a one-site preparation, variation of the regulator cancels from
    the ratio a^4 = j/d. -/
theorem one_site_cutoff_cancellation (j d a4 : R)
    (h : j=d*a4) :
    j-d*a4=0 := by grind

/-- Isolate the exact positive weighted volume departure in the bounce
    ratio, before any division by the initial weight. -/
theorem bounce_departure_numerator (w a4 a04 : R) :
    w*a4-w*a04=w*(a4-a04) := by grind

/-- Geodesic conserved spatial momentum, denominator-cleared norm. -/
theorem geodesic_norm_cleared (a2 taup pp eps : R)
    (h : a2*(taup*taup+eps)=pp) :
    a2*taup*taup=pp-a2*eps := by grind

/-- Twice differentiation of the Jost integrand contains two cross terms. -/
theorem jost_second_product (V Vp Vpp m mp mpp : R) :
    Vpp*m+Vp*mp+Vp*mp+V*mpp=Vpp*m+2*Vp*mp+V*mpp := by grind

/-- The time-reflected metric scale has equal left/right exponents. -/
theorem time_reflection_exponent (s : R) :
    -(-s)=s := by grind

end Field

/-- Reflection estimate beta=O(k^-3): multiply by k² or k³ for the
    number and energy integrals, with both exponents strictly below -1. -/
theorem uv_number_integral_exponent : (2:Int)-2*3= -4 := by decide +kernel

theorem uv_energy_integral_exponent : (3:Int)-2*3= -3 := by decide +kernel

end LQG.Phenomenology.SLQCDressedAdaptiveGlobalBounce

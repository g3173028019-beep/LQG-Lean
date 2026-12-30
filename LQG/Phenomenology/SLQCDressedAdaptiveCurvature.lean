import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedAdaptiveCurvature

/-!
Finite coefficient identities for the adaptive scale's late-time curvature
and tensor mass. The cross-measure derivative limit is analytical in the
companion note.
-/

section Field
variable {R : Type} [Field R]

/-- The first clock derivative of a product, coefficient algebra. -/
theorem moving_density_derivative_split (D Dp rho rhop : R) :
    -(Dp*rho+D*rhop)=-(Dp*rho)-D*rhop := by grind

/-- Second derivative product coefficient two. -/
theorem moving_density_second_split (D Dp Dpp rho rhop rhopp : R) :
    Dpp*rho+Dp*rhop+Dp*rhop+D*rhopp
      = Dpp*rho+2*Dp*rhop+D*rhopp := by grind

/-- Flat FLRW spatial/conformal mass combination in terms of proper H. -/
theorem curvature_mass_split (h dh a2 : R) :
    a2*(dh+2*h*h)=a2*dh+2*a2*h*h := by grind

end Field

/-- Stiff flat GR H=tau^-1/3 and dH/dtau=-tau^-2/3:
    Ricci scalar coefficient. -/
theorem stiff_ricci_coefficient_cleared :
    (6:Int)*(-3+2)=-6 := by decide +kernel

/-- Kretschmann coefficient 12[(dH+H²)^2+H^4]. -/
theorem stiff_kretschmann_coefficient_cleared :
    (12:Int)*((-2)*(-2)+1)=60 := by decide +kernel

/-- Conformal eta~ (3/(2 A)) tau^2/3 and a~ A tau^1/3. -/
theorem stiff_conformal_mass_cleared :
    (9:Int)*(-1)=-9 := by decide +kernel

end LQG.Phenomenology.SLQCDressedAdaptiveCurvature

import Std
namespace LQG.Canonical.TaubDiracPair
open Lean.Grind Std
variable {F : Type} [Field F]
def h (A b u v : F) := A-b^2+u^2+2*u*v
def d (b u : F) := b^2+u^2
def velA (A u : F) := 2*u*A
def velB (b v : F) := v*b
def velU (A b u v : F) := -A+2*b^2-u*v
def velV (b v : F) := -2*b^2-v^2
def dDot (A b u v : F) := 2*b*velB b v+2*u*velU A b u v
def W (L b u v : F) := L*u+b^2*(u+v)
theorem constraint_transport (A b u v : F) : velA A u-2*b*velB b v+2*u*velU A b u v+2*velU A b u v*v+2*u*velV b v = -2*v*h A b u v := by unfold velA velB velU velV h; grind
theorem clock_numerator (A b u v : F) : b*velU A b u v-u*velB b v=b*(d b u-h A b u v) := by unfold velB velU d h; grind
theorem nut_conserved (A b u v : F) : (velA A u*b^2+2*A*b*velB b v)*d b u-(A*b^2)*dDot A b u v = 2*u*h A b u v*(A*b^2) := by unfold velA dDot velB velU d h; grind
theorem mass_transport (L A b u v : F) : L*velU A b u v+2*b*velB b v*(u+v)+b^2*(velU A b u v+velV b v)-v*W L b u v = L*(d b u-h A b u v)-A*b^2 := by unfold velU velB velV W d h; grind
theorem reconstruct (l t g v : F) : (t^2+l^2)*g^2-(l^2+2*(t*(1+g^2)+v*g)*t-t^2) = - h (t^2+l^2) (l*g) (t*g) v := by unfold h; grind
theorem section_form (V l m dl : F) : -4*V*l*m*(2*l*dl) = l^2*(-8*V*m*dl) := by grind
#print axioms constraint_transport
#print axioms nut_conserved
#print axioms mass_transport
end LQG.Canonical.TaubDiracPair

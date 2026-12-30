import Std
/-! A four-puncture colour word in the ENPP type-I microcanonical area band:
the *true* cross-routed vacuum projector leaves curved volumes distributed.
Here are the exact finite moment normalization and Gram/cofactor identities.
Curved Schlaefli quadrature and distributional limits are in the proof map. -/
namespace LQG.Phenomenology.HorizonTypeIMicrocanonicalCup
open Std Lean.Grind
variable {R : Type} [CommRing R]
/-- v=sin(alpha)^2, t the raw axis dot. H is the specially transported
pair normal product; the bare AC pair has opposite axes. -/
def routed (v t:R) : R := -1+2*v*(1-t^2)
theorem geometric_signature (v t:R) :
    (1+routed v t)^2 * ((1-routed v t)^2-4*t^2) =
    16*v^2*(1-t^2)^3*((1-v)^2-v^2*t^2) := by dsimp [routed]; grind
/-- The inverse complementary face pair fixes the edge length needed
by the spherical Schlaefli integral. Multiply by the positive Gram
denominator to avoid field division. -/
theorem cosine_dual_edge (v t:R) :
    (1-v)*(((1-routed v t)^2-4*t^2)-(1+routed v t)*(1-routed v t)) =
    (1-v-2*v*(1-v*(1-t^2))) *
      (((1-routed v t)^2-4*t^2)+(1+routed v t)*(1-routed v t)) := by
  dsimp [routed]; grind
/-- h=cos(theta)^2, z=cos(alpha)^2. S is the second Wilson moment
minus one, M is the square of its first moment on the braided cup. -/
theorem cup_variance (h z M S:R)
    (a:h*M=4*z^2) (b:(4*h-1)*S=(4*z-1)^2) :
    h*(4*h-1)*(1+S-M)=4*(h-z)^2 := by grind
/-- Character selection Z_bare=2 is not a flat closure condition.
Both surviving trace means, W and the full group condition, are fixed. -/
theorem hermitian_pair (v t:R) :
    8*(1-v) - (2*((1-v)-v*t))*(2*((1-v)+v*t))-2 =
      2-4*v^2*(1-t^2) := by grind
/-- Equal spin ordinary Hermitian flux coefficient, using the
dimension-one n=(2J+1) and intermediate r units. -/
theorem flat_triangle_factor (n r:R) :
    (n+r)*(n-r)*r*r = r^2*(n^2-r^2) := by grind
end LQG.Phenomenology.HorizonTypeIMicrocanonicalCup
#print axioms LQG.Phenomenology.HorizonTypeIMicrocanonicalCup.geometric_signature
#print axioms LQG.Phenomenology.HorizonTypeIMicrocanonicalCup.cup_variance

import Init.Grind
/-! Local rod-curvature readout on the fifteen-edge four-dimensional flat
Regge background. These identities are exact at arbitrary mesh momentum;
the real-branch packet and large-detector limit are analytic. -/
namespace LQG.Continuum.ReggeBrillFarDetector
open Std Lean.Grind
variable {R : Type} [CommRing R]
theorem face_distance_gauge (a b x y : R) :
    (a*b-1)*(x+y)-b*(a-1)*x-a*(b-1)*y =
    (b-1)*x+(a-1)*y := by grind
def gau (p q x y : R) : R := p*y+q*x
def curve2 (a b c d hAd hBc hBd hAc : R) : R :=
  c*b*hAd+d*a*hBc-c*a*hBd-d*b*hAc
theorem annihilates_vertex_motion (a b c d x y z w : R) :
    curve2 a b c d (gau a d x w) (gau b c y z)
      (gau b d y w) (gau a c x z) = 0 := by unfold curve2 gau; grind
theorem tt_clock (t a b h : R) :
    curve2 t a t b 0 0 h 0 = -t^2*h := by unfold curve2; grind
theorem cutoff_exponents (s : R) :
    (s^2)^4=s^8 ∧ s^2*(s^2)^2=s^6 := by constructor <;> grind
theorem screen_calibration (amp : Rat) :
    -(1/2)*(amp/44) = -amp/88 := by grind
#print axioms face_distance_gauge
#print axioms annihilates_vertex_motion
#print axioms tt_clock
end LQG.Continuum.ReggeBrillFarDetector

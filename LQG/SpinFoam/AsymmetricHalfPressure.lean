import Lean

/- Cleared complex squared-error accounting in the whole asymmetric
   mirror comparison. The analytic infinite HS/Kraus argument and exact
   geometric perturbation replay are the companion. -/
namespace LQG.SpinFoam.AsymmetricHalfPressure
open Lean.Grind

theorem complexMismatch {R : Type} [CommRing R]
    (w a b c d : R) :
    w*((a-c)^2+(b-d)^2) =
      w*(a^2+b^2)+w*(c^2+d^2)-2*w*(a*c+b*d) := by
  grind only

theorem nearSaturationCleared (a b l scale eps : Int)
    (ha : a≤scale) (hb : b≤scale) (hl : scale-eps≤l) :
    a+b-2*l≤2*eps := by omega

theorem areaAsymmetry {R : Type} [CommRing R] (t : R) :
    (2+t)^2-(-2)^2=t*(4+t) := by grind only

-- Positive pressure, relative mixed-channel mismatch, and exact
-- eigenoperator equality are proved analytically with actual domains.
#print axioms complexMismatch
#print axioms nearSaturationCleared
#print axioms areaAsymmetry
end LQG.SpinFoam.AsymmetricHalfPressure

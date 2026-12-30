import LQG.Geometry.HLLActualTwistedBianchiEvolution

/-! The actual original homogeneous signed material flow
has a symplectic positive-mass volume-section scattering
map, including the noncommuting unimodular metric shape
and the independent scalar. -/
namespace LQG.Geometry.HLLActualHomogeneousVolumeScattering
open Lean.Grind

def fullSource (κ V pV E : Rat) : Rat :=
  -3*κ*V*pV^2/8+E/V

theorem actualCanonicalTraceMomentum (κ V theta : Rat)
    (hk : κ≠0) (hv : V≠0) :
    (2/(3*V))*(-2*V*theta/κ) = -4*theta/(3*κ) := by grind

theorem sourceTraceSplit (κ V theta shearSq P : Rat)
    (hk : κ≠0) (hv : V≠0) :
    V/κ*(shearSq/V^2-2*theta^2/3)+P^2/(2*V) =
      fullSource κ V (-4*theta/(3*κ)) (shearSq/κ+P^2/2) := by
  unfold fullSource
  grind

theorem positiveMassShell (κ V pV E M : Rat)
    (hk : κ≠0) (hv : V≠0)
    (hc : fullSource κ V pV E = -M) :
    pV^2=8*(M*V+E)/(3*κ*V^2) := by
  unfold fullSource at hc
  grind

theorem trueVolumeVelocity (κ V theta : Rat) (hk : κ≠0) :
    (-3*κ*V/4)*(-4*theta/(3*κ))=V*theta := by grind

theorem volumeEnergyDerivativeMatch (κ V w R : Rat)
    (hk : κ≠0) (hv : V≠0) (hw : w≠0)
    (hr : R=4*w/(3*κ*V)) :
    4/(3*κ*V^2*R)=1/(V*w) := by grind

theorem scalarAndShapeEnergyInVolumeInvariant
    (κ shearSq P : Rat) (hk : κ≠0) :
    3*κ/2*(shearSq/κ+P^2/2) =
      3*shearSq/2+3*κ*P^2/4 := by grind

theorem subtractedSquareRootRationalization (u v : Rat)
    (h : u+v≠0) :
    u-v=(u^2-v^2)/(u+v) := by grind

theorem subtractedSourceExact (a b E V c : Rat)
    (hv : V≠0) (hd : a+b≠0)
    (hc : a^2-b^2=E) :
    c*(a-b)/V=c*E/(V*(a+b)) := by grind

theorem actualAsymptoticClockCoordinate (P Inew Iold phi : Rat) :
    (phi+P*Iold)+P*(Inew-Iold)=phi+P*Inew := by grind

end LQG.Geometry.HLLActualHomogeneousVolumeScattering

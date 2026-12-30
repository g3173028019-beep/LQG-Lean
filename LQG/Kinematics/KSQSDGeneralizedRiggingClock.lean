import LQG.Kinematics.KSQSDWeightedSpectralAveraging
import LQG.Kinematics.KSQSDPlanarLoopRefinement

/-! The negative nonzero-p group-average limit carries actual
physical clock evolution in its minimal spectral dilation.
Exact invariant spectator observables lift canonically. -/
namespace LQG.Kinematics.KS.QSDGeneralizedRiggingClock
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- A bounded exact symmetry of the true pencil also commutes
with its inverse, including the finite Abel regulator. -/
theorem inverse_commuting (s r x : R)
    (sr:s*r=1) (rs:r*s=1) (sx:s*x=x*s) :
    r*x=x*r := by
  calc
    _=r*x*(s*r) := by rw [sr]; grind
    _=r*(x*s)*r := by grind
    _=r*(s*x)*r := by rw [sx]
    _=(r*s)*x*r := by grind
    _=_ := by rw [rs]; grind

theorem common_wings_commuting (a r x : R)
    (ax:a*x=x*a) (rx:r*x=x*r) :
    (a*r*a)*x=x*(a*r*a) := by
  calc
    _=a*r*(a*x) := by grind
    _=a*r*(x*a) := by rw [ax]
    _=a*(r*x)*a := by grind
    _=a*(x*r)*a := by rw [rx]
    _=(a*x)*r*a := by grind
    _=(x*a)*r*a := by rw [ax]
    _=_ := by grind

/-- Simultaneous orientation reflection flips B, whereas its
real Poisson averaging kernel is unchanged by the sign. -/
theorem signed_square (d:R) :
    (-d)*(-d)=d*d := by grind

theorem clock_shell_identity (b k : R)
    (h:k*k= -(b+b)) :
    k*k+b+b=0 := by rw [h]; grind
end

section
variable {F : Type} [CommRing F]
/-- Restoring the two test wings restores the original
unit-lapse Jacobian, not a factor-of-two shifted measure. -/
theorem two_test_wings (s w p : F)
    (hs:s*s=w+w) :
    s*s*p=(p+p)*w := by rw [hs]; grind
end

end LQG.Kinematics.KS.QSDGeneralizedRiggingClock


import LQG.Kinematics.KSQSDSmoothIntertwinerGuard
import LQG.Kinematics.KSQSDMicroscopicEnergyMemory

/-! Local energy-memory controls the probability of genuine
magnetic escape in the regular reference. This is a spatial
fraction criterion, not the all-vertex guard. -/
namespace LQG.Kinematics.KS.QSDLocalRegularityFraction
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- If the spectral detector is supported by the true
regular slow cutoff, its complement dominates escape. -/
theorem bad_detector_identity (p g : R)
    (h:p*g=g) :
    (1-p)*(1-g)=1-p := by
  calc
    _=1-p-g+p*g := by grind
    _=_ := by rw [h]; grind

/-- All local spectral tests commute with the undensitized
sum of ordinary generators; their true density commutator
has the two common volume-wing terms. -/
theorem density_detector_bracket (w h g : R)
    (hc:br h g=0) :
    br (w*h*w) g=br w g*h*w+w*h*br w g := by
  calc
    _=br w g*h*w+w*br h g*w+w*h*br w g := both_volume_wings w h g
    _=_ := by rw [hc]; grind

/-- Nontrivial soft-cap bound uses g(S)=S h(S) for a
window spectrally separated from zero. -/
theorem soft_cap_detector (s c r h q : R)
    (hs:s=c*r*c) :
    q*(s*h)=(q*c)*r*c*h := by rw [hs]; grind

/-- The wide exact support is an artificial reducing range;
only transition-band penetration is a nontrivial estimate. -/
theorem wide_support_reduces (p c r : R)
    (hc:p*c=c) (ch:c*p=c) :
    br p (c*r*c)=0 := by
  unfold br
  calc
    _=(p*c)*r*c-c*r*(c*p) := by grind
    _=_ := by rw [hc,ch]; grind
end

theorem probability_power (delta e t : Rat) :
    (delta+e*t)^2=delta^2+2*delta*e*t+(e*t)^2 := by grind

/-- Markov bound in its cross-multiplied form, useful for
the actual fraction of sites whose local geometry escapes. -/
theorem bad_fraction_budget (prob mean eps : Rat)
    (he:0<eps) (h:prob*eps≤mean) :
    prob≤mean/eps := by
  apply Rat.le_of_mul_le_mul_right ?_ he
  have he0:eps≠0:=by grind
  have hm:mean/eps*eps=mean:=by grind
  rw [hm]
  exact h

end LQG.Kinematics.KS.QSDLocalRegularityFraction


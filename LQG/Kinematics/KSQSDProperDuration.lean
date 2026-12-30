import LQG.Kinematics.KSQSDProperClockLocalityCorrection
import LQG.Kinematics.KSQSDUndensitizedSelfAdjoint

/-! Proper-duration calibration on a genuine positive-frequency
sector of the homogeneous scalar-selected ordinary QSD. Neither
inverse volume nor inverse frequency is a commuting scalar. -/
namespace LQG.Kinematics.KS.QSDProperDuration
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

theorem ordered_velocity_inverse (a b k ki : R)
    (ab:a*b=1) (ba:b*a=1) (kk:k*ki=1) (ik:ki*k=1) :
    (a*k*a)*(b*ki*b)=1 ∧ (b*ki*b)*(a*k*a)=1 := by
  constructor
  · calc
      _=a*k*(a*b)*ki*b := by grind
      _=a*(k*ki)*b := by rw [ab]; grind
      _=(a*b) := by rw [kk]; grind
      _=1 := ab
  · calc
      _=b*ki*(b*a)*k*a := by grind
      _=b*(ki*k)*a := by rw [ba]; grind
      _=(b*a) := by rw [ik]; grind
      _=1 := ba

/-- Commutation with the integrated proper rate is not assumed.
The inverse rate inherits a derivative by the exact inverse law. -/
theorem rate_derivative (s r c : R)
    (sr:s*r=1) (rs:r*s=1) :
    br r c= -(r*br s c*r) :=
  LQG.Kinematics.KS.QSDProperClockLocalityCorrection.inverse_volume_derivative r s c rs sr

/-- Normalizing the integral requires two square-root wings.
This is the actual completeness identity for a two-bin partition. -/
theorem two_bin_complete (q x y b : R)
    (h : x+y=q) (hb:b*q*b=1) :
    b*x*b+b*y*b=1 := by
  calc
    _=b*(x+y)*b := by grind
    _=1 := by rw [h,hb]

/-- A geometric effect and its complement give the same time-bin
effect, even when the geometry does not commute with the rate. -/
theorem effect_complement (b r x : R) :
    b*r*x*r*b+b*r*(1-x)*r*b=b*(r*r)*b := by grind

theorem regional_duration_difference (r a c : R)
    (ac:a=c+r) :
    anti r a-anti r c=anti r r := by
  unfold anti
  rw [ac]
  grind
end

/-- Strict positivity of an integrated proper clock is a uniform
finite-interval statement, not a sharp conjugate-position claim. -/
theorem positive_interval_bounds (duration rateLower rateUpper obs : Rat)
    (ht:0<duration) (hl:0<rateLower)
    (he:duration*rateLower≤obs ∧ obs≤duration*rateUpper) :
    0<obs ∧ obs≤duration*rateUpper := by
  have h := Rat.mul_pos ht hl
  grind

end LQG.Kinematics.KS.QSDProperDuration


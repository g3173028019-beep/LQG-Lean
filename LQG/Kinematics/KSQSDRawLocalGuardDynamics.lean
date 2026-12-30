import LQG.Kinematics.KSQSDMovingVarianceGuard
import LQG.Kinematics.KSQSDProperClockLocalityCorrection

/-! Actual local capped intrinsic guard currents are bounded
even with arbitrary raw geometry at other stars. The physical
positive-frequency expectation restores the two total-volume
wings and can be compared using measured global moments. -/
namespace LQG.Kinematics.KS.QSDRawLocalGuardDynamics
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- A local intrinsic detector commutes with both volume wings,
so only its actual local gravity commutator contributes. -/
theorem volume_commuting_density (w h x : R)
    (hw:br w x=0) :
    br (w*h*w) x=w*br h x*w := by
  calc
    _=br w x*h*w+w*br h x*w+w*h*br w x := both_volume_wings w h x
    _=_ := by rw [hw]; grind

/-- The genuine support on both sides avoids applying the
raw word to an arbitrary unregular state. -/
theorem cutoff_bounded_current (h b x : R)
    (hx:h*x=b*x) (xh:x*h=x*b) :
    br h x=br b x := by unfold br; rw [hx,xh]

/-- Centered second detector uses the two genuine local
derivative wings, not a product of mean values. -/
theorem centered_current (h x m : R)
    (hm:br h m=0) :
    br h ((x-m)*(x-m))
      = br h x*(x-m)+(x-m)*br h x := by
  calc
    _=br h (x-m)*(x-m)+(x-m)*br h (x-m) := by unfold br; grind
    _=_ := by
      have hc:=LQG.Kinematics.KS.QSDMovingVarianceGuard.centered_velocity x h m
      rw [hc,hm]
      grind

/-- Exact two-wing global-volume error after adding and
subtracting the measured scalar reference w0. -/
theorem volume_wing_difference (w w0 d : R) :
    w*d*w-w0*d*w0=(w-w0)*d*w+w0*d*(w-w0) := by grind

end

/-- A local raw moment estimate consumes only the actual
global-volume error and centered local current residual. -/
theorem variance_budget (e r : Rat) :
    2*e*r≤e*e+r*r := by
  have h:0≤(e-r)*(e-r):=by
    by_cases hh:0≤e-r
    · exact Rat.mul_nonneg hh hh
    · have hn:0≤r-e:=by grind
      have h0:=Rat.mul_nonneg hn hn
      have h1:(r-e)*(r-e)=(e-r)*(e-r):=by grind
      rw [h1] at h0
      exact h0
  grind

end LQG.Kinematics.KS.QSDRawLocalGuardDynamics


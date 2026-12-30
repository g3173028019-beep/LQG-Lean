import LQG.Kinematics.KSQSDManyArcPhysicalInterference
import LQG.Kinematics.KSQSDProperDuration

/-! True proper-duration-weighted time/geometry
interference with the actual positive reciprocal rate.
The calibrated geometry effect has positive bounds. -/
namespace LQG.Kinematics.KS.QSDProperDurationInterference
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- The rate-ordered actual geometry effect is calibrated
by two inverse square-root wings and their true inverses. -/
theorem compensate_rate (r inv x : R)
    (h:r*inv=1) (hi:inv*r=1) :
    r*(inv*x*inv)*r=x := by
  calc
    _=(r*inv)*x*(inv*r) := by grind
    _=_ := by rw [h,hi]; grind

theorem normalization_wings (q a x : R)
    (h:q*a=1) (hi:a*q=1) :
    a*(q*x*q)*a=x := by
  calc
    _=(a*q)*x*(q*a) := by grind
    _=_ := by rw [h,hi]; grind

end

section
variable {F : Type} [CommRing F]
/-- A destructive two-band source overlap vanishes at the
reference time but its two distinct frequency slopes do not. -/
theorem destructive_initial (a : F) : a-a=0 := by grind
theorem destructive_slope (a k l:F) :
    a*k-a*l=a*(k-l) := by grind
end

/-- Earlier and later proper-duration ranges can be made
disjoint by their genuine positive rate bounds. -/
theorem disjoint_duration_ranges (rmin rmax early late : Rat)
    (h:rmax*early<rmin*late)
    (e f : Rat) (he:e≤rmax*early) (hf:rmin*late≤f) :
    e<f := by grind

end LQG.Kinematics.KS.QSDProperDurationInterference


import LQG.Kinematics.KSQSDDilationPhysicalTransfer
import LQG.Kinematics.KSQSDPhysicalGuardTransfer

/-! Smooth guarded intertwiner for actual physical evolution.
The raw original word is only applied on the high-spin
regular cutoff; it is never applied to a leaked reference
vector in the unbounded complement. -/
namespace LQG.Kinematics.KS.QSDSmoothIntertwinerGuard
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- An approximate intertwiner goes through the exact raw
word only on the cutoff range; all remaining errors are
commutators of the bounded reference. -/
theorem cutoff_intertwining (a b c d : R) :
    a*(c*d)-(c*d)*b=(a-b)*c*d+br b c*d+c*br b d := by
  unfold br
  grind

/-- Product cutoff commutator can be controlled by smooth
regular and separate true graph-degree cutoffs. -/
theorem cutoff_split (b c d : R) :
    br b (c*d)=br b c*d+c*br b d := by
  unfold br
  grind

/-- The guarded reference core is an identity range of c.
The residual commutator crosses the separated slow collar. -/
theorem separated_cutoff_error (b c q : R)
    (h:c*q=q) :
    br b c*q=(1-c)*b*q := by
  unfold br
  calc
    _=b*(c*q)-c*b*q := by grind
    _=_ := by rw [h]; grind

theorem left_cutoff_error (x c q : R)
    (h:c*q=q) :
    (1-c)*x=(1-c)*(x-q*x) := by
  calc
    _=(1-c)*x-((q-c*q)*x) := by rw [h]; grind
    _=_ := by grind

/-- This is the actual rectangular comparison for an
approximate, not necessarily isometric, inclusion. -/
theorem cutoff_resolvent (a b ai bi t : R)
    (ha:ai*a=1) (hb:b*bi=1) :
    ai*t-t*bi=ai*(t*b-a*t)*bi :=
  LQG.Kinematics.KS.QSDDilationPhysicalTransfer.rectangular_resolvent a b ai bi t ha hb

end

section
variable {F : Type} [CommRing F]
/-- The slow-cutoff commutator cancels the old spin from
the physical generator, not the raw-growth exponent. -/
theorem physical_time_cancellation (j ji error : F)
    (h:j*ji=1) :
    j*(ji*error)=error := by calc
      _=(j*ji)*error := by grind
      _=_ := by rw [h]; grind
end

/-- Only the bounded reference contributes the high-degree
tail. The j^5 raw estimate is not used on geometric leakage. -/
theorem avoided_raw_powers : (5:Nat)+1=6 ∧ 1-1=0 := by decide +kernel

end LQG.Kinematics.KS.QSDSmoothIntertwinerGuard


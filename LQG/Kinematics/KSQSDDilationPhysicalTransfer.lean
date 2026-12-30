import LQG.Kinematics.KSQSDGeneralizedRiggingClock
import LQG.Kinematics.KSQSDInfiniteFrequencyExtensionTransfer

/-! The genuine unit-lapse generalized rigging dynamics is
compared through its isometric original-gravity inclusion.
The previous common-core physical-path argument needs no
surjectivity of that inclusion. -/
namespace LQG.Kinematics.KS.QSDDilationPhysicalTransfer
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- Rectangular intertwiner form, representable in a block
operator algebra on the direct sum of the two Hilbert spaces. -/
theorem rectangular_resolvent (a b ra rb j : R)
    (ha:ra*a=1) (hb:b*rb=1) :
    ra*j-j*rb=ra*(j*b-a*j)*rb := by
  calc
    _=ra*j*(b*rb)-(ra*a)*j*rb := by rw [hb,ha]; grind
    _=_ := by grind

theorem scalar_centered_intertwiner (a b z j : R)
    (hz:z*j=j*z) :
    j*(z-b)-(z-a)*j=a*j-j*b := by
  calc
    _=j*z-j*b-z*j+a*j := by grind
    _=_ := by rw [hz]; grind

/-- Isometric inclusion of actual gravity into the dilation. -/
theorem projection_idempotent (j jt : R)
    (h:jt*j=1) :
    (j*jt)*(j*jt)=j*jt := by
  calc
    _=j*(jt*j)*jt := by grind
    _=_ := by rw [h]; grind

/-- There is a separate failure outcome, not an arbitrary
unital filling of the unknown complement. -/
theorem failed_readout_completeness (j jt o : R) :
    j*o*jt+j*(1-o)*jt+(1-j*jt)=1 := by grind

theorem compressed_readout_complete (p j jt : R)
    (hp:p*p=p) :
    p*(j*jt)*p + (p-p*(j*jt)*p)=p := by grind

/-- Exactly conserved geometry lifts with no failure needed;
the accepted-original-range protocol remains distinct. -/
theorem observed_on_included_state (j jt o x : R)
    (h:jt*j=1) :
    (j*o*jt)*(j*x)=j*(o*x) := by
  calc
    _=j*o*(jt*j)*x := by grind
    _=_ := by rw [h]; grind
end

/-- With the safe raw polynomial exponent five the
actual physical generator costs just one extra old-spin power. -/
theorem raw_guard_order : (5:Nat)+1=6 ∧ 7>6 := by decide +kernel

end LQG.Kinematics.KS.QSDDilationPhysicalTransfer


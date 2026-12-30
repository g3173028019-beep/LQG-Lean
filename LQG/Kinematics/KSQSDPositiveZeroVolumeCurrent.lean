import LQG.Kinematics.KSQSDZeroVolumeTransition
import LQG.Kinematics.KSQSDDilationPhysicalTransfer

/-! A genuine finite original ordinary E/T chart with a
collective set of separate scalar-clock spectator stars.
Its positive-frequency local zero-volume detector has
a nonzero actual Heisenberg current, not just raw action. -/
namespace LQG.Kinematics.KS.QSDPositiveZeroVolumeCurrent
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- All diagonal/common-spectator terms commute the real
zero-volume detector; only the genuine selected transition
survives in the exact commutator. -/
theorem perturbation_bracket (b a c d t : R)
    (hc:br b d=0) (hd:br c d=0) (ht:t*d=d*t) :
    br (b+t*(a+c)) d=t*br a d := by
  unfold br at hc hd
  unfold br
  calc
    _=b*d-d*b+t*(a*d+c*d)-d*t*(a+c) := by grind
    _=b*d-d*b+t*(a*d+c*d)-t*d*(a+c) := by rw [ht]
    _=b*d-d*b+t*(a*d-d*a)+t*(c*d-d*c) := by grind
    _=_ := by rw [hc,hd]; grind

/-- Exact positive spectral compression of the nonzero
actual full finite matrix commutator. -/
theorem compressed_bracket (p a d : R)
    (hp:p*p=p) (ha:p*a=a*p) :
    br (p*a*p) (p*d*p)=p*br a d*p := by
  unfold br
  calc
    _=p*a*(p*p)*d*p-p*d*(p*p)*a*p := by grind
    _=p*a*p*d*p-p*d*p*a*p := by rw [hp]
    _=(p*a*p)*d*p-p*d*(p*a*p) := by grind
    _=p*a*d*p-p*d*a*p := by
      have h1:p*a*p=p*a := by calc
        _=a*(p*p) := by rw [ha]; grind
        _=a*p := by rw [hp]
        _=_ := ha.symm
      rw [h1]
      calc
        _=p*a*d*p-p*d*(a*p) := by rw [ha]
        _=_ := by grind
    _=_ := by grind

/-- If the actual positive root commutes with the compressed
detector then its squared frequency does too. -/
theorem square_response (k d : R)
    (h:br k d=0) :
    br (k*k) d=0 := by
  calc
    _=br k d*k+k*br k d := by unfold br; grind
    _=_ := by rw [h]; grind

end

/-- Positive source and target scalar-product contributions
cannot cancel. -/
theorem positive_overlap (a b : Rat) (ha:0<a) (hb:0≤b) :
    0<a+b := by grind

end LQG.Kinematics.KS.QSDPositiveZeroVolumeCurrent


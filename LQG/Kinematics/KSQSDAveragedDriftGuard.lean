import LQG.Kinematics.KSQSDRawLocalGuardDynamics
import LQG.Kinematics.KSQSDMovingVarianceGuard

/-! Fast-frequency off-diagonal current errors can be absorbed
into a small corrected slow observable; instantaneous closure
is stronger than needed for actual physical path control. -/
namespace LQG.Kinematics.KS.QSDAveragedDriftGuard
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

theorem correction_commutator (k x y : R) :
    br k (x-y)=br k x-br k y := by unfold br; grind

/-- One inverse old-spin correction absorbs the actual
bounded fast commutator after multiplying by the physical
old-spin factor. -/
theorem scaled_corrector (k x y j ji : R)
    (hj:j*ji=1) (hjk:k*ji=ji*k) :
    j*br k (x-ji*y)=j*br k x-br k y := by
  calc
    _=j*(br k x-br k (ji*y)) := by rw [correction_commutator]
    _=j*br k x-j*br k (ji*y) := by grind
    _=_ := by
      have he:br k (ji*y)=ji*br k y := by
        unfold br
        calc
          _=(k*ji)*y-ji*y*k := by grind
          _=_ := by rw [hjk]; grind
      rw [he]
      calc
        _=j*br k x-(j*ji)*br k y := by grind
        _=_ := by rw [hj]; grind

theorem corrected_source (d r b slow dy : R)
    (h:d=r+b) (hr:r=slow+dy) :
    d-dy=b+slow := by rw [h,hr]; grind

end

/-- A discrete exact summation-by-parts analogue of the
continuous triangular averaging corrector. -/
def triangleDifference (f : Nat → Rat) : Nat → Rat
  | 0=>0
  | n+1=>triangleDifference f n+(n+1:Nat)*(f (n+1)-f n)

def prefixSum (f : Nat → Rat) : Nat → Rat
  | 0=>0
  | n+1=>prefixSum f n+f n

theorem triangle_telescopes (f : Nat → Rat) :
    ∀ n : Nat, triangleDifference f n=(n:Rat)*f n-prefixSum f n := by
  intro n
  induction n with
  | zero=>simp [triangleDifference,prefixSum]; grind
  | succ n ih=>
    simp only [triangleDifference,prefixSum,ih]
    have h : ((n+1:Nat):Rat)=(n:Rat)+1 := by simp
    rw [h]
    grind

end LQG.Kinematics.KS.QSDAveragedDriftGuard


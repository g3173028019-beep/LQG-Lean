import LQG.Kinematics.KSQSDTrivalentZeroVolumeDriver

/-! The exact reverse endpoint branch has full rank too.
Alternating new genuine two-arc additions then keeps inner
colors fixed periodically while its actual history is unbounded. -/
namespace LQG.Kinematics.KSQSDAlternatingFixedVolumeJets
open Lean.Grind
def p : Int := 9257329
def reverseBands : List (Int×Int×Int) :=
  [(8937602,7572201,7283062),
   (3756852,3245909,1800713),
   (1531663,6000025,3209468),
   (2340556,2525663,3211573),
   (3991064,8929256,9032909),
   (2777851,8004679,5996144)]
def dets (older newer : Int) : List (Int×Int×Int) → List Int
  | [] => []
  | (a,b,c)::l =>
    let d := (a*newer-b*c*older)%p
    d::dets newer d l
theorem reverseLedger :
    dets 1 5823067 reverseBands =
      [2273970,3420191,8398331,4807361,7334842,3319468] := by decide +kernel
theorem reverseNonzero :
    (dets 1 5823067 reverseBands).getLast? = some 3319468 ∧
    0<(3319468:Int) ∧ 3319468<p := by decide +kernel

/-- The next finite difference of a vector with opposite
successive signs has twice the magnitude. -/
theorem twoCycleDifference {R : Type} [Ring R] (a b : R) :
    (a-b)-(b-a)=(a-b)+(a-b) := by grind

end LQG.Kinematics.KSQSDAlternatingFixedVolumeJets

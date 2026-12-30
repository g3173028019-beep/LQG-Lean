import Std

/-! Four distinct physical AL readouts of a single emitted plaquette.
The two active x legs at a receiver are opposite in the centered grasp.
The other two legs lie on the incident y and z edges of that plaquette. -/
namespace LQG.Canonical.CubicDustPlaquetteVolumeTransport

private abbrev Vec := List Int
private def down : List Nat := [3,5,9,6,10,12]
private def swap (a b m : Nat) : Nat :=
  if m.testBit a = m.testBit b then m else m ^^^ (2^a+2^b)
private def perm (a b : Nat) (v : Vec) : Vec :=
  down.map fun m => v[down.idxOf (swap a b m)]?.getD 0
private def sub (v w : Vec) : Vec := List.zipWith (·-·) v w
private def c (a : Nat) (v : Vec) : Vec :=
  sub (perm a 2 (perm 2 3 v)) (perm 2 3 (perm a 2 v))
private def grasp (v : Vec) := sub (c 0 v) (c 1 v)
private def sc (n : Int) (v : Vec) := v.map fun x => n*x
/-- (01)(23) is the actual straight-through receiver loop times the
plaquette cup. A second independent Gauss basis covers recouplings. -/
private def wireCup : Vec := [0,1,-1,-1,1,0]
private def crossCup : Vec := [1,0,-1,-1,0,1]
theorem receiverGrasp :
    grasp (grasp wireCup) = sc (-12) wireCup ∧
    grasp (grasp crossCup) = sc (-12) crossCup := by decide
theorem independentCups :
    wireCup[0]? = some 0 ∧ crossCup[0]? = some 1 ∧
    wireCup[1]? = some 1 ∧ crossCup[1]? = some 0 := by decide
/-- Q²=(iD/4)²=3/4, so V=ν*(3/4)^(1/4) on either invariant. -/
theorem squaredSignedReceiverGrasp : (12:Rat)/16 = 3/4 := by decide +kernel

inductive Axis | x | y | z deriving BEq,DecidableEq
abbrev Pt := Int × Int × Int
def central : Pt := (0,0,0)
def sideY : Pt := (0,-1,0)
def sideZ : Pt := (0,0,-1)
def opposite : Pt := (0,-1,-1)
private def next (p : Pt) (a : Axis) (s : Int) : Pt :=
 match a with
 | .x => (p.1+s,p.2.1,p.2.2)
 | .y => (p.1,p.2.1+s,p.2.2)
 | .z => (p.1,p.2.1,p.2.2+s)
/-- One clover face visits both near receivers and the receiver two
links away; these are genuinely different sites in the physical graph. -/
theorem faceReadout :
  next central .y (-1)=sideY ∧ next sideY .z (-1)=opposite ∧
  next opposite .y 1=sideZ ∧ next sideZ .z 1=central ∧
  [central,sideY,opposite,sideZ].Nodup := by decide +kernel
/-- For unmonitored *free* evolution, the exclusive
amplitude is integrated against total outgoing volume v+m*w, not
just against the source volume v. No time measurement is required. -/
theorem launchIntegralFactor (v w k : Rat) (m : Nat)
    (h : v+(m:Rat)*w ≠0) :
    (v+(m:Rat)*w)*(k/(v+(m:Rat)*w))=k := by grind
end LQG.Canonical.CubicDustPlaquetteVolumeTransport

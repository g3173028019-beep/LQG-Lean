import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Actual cap compact-alternative separation and flat-lift time-sign
   counts for the original independent-area geometric family. -/
namespace LQG.SpinFoam.AnglePreparedIndependentArea
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def tilt (x : Nat) : Int :=
  if x==1 then 2 else if x==2 then -2 else if x==4 then 5 else 3
def sideTime (t : Nat × Nat × Nat) : List Bool :=
  [decide (tilt t.1 > tilt (t.2.1-t.1)),
   decide (tilt (t.2.1-t.1)>tilt (t.2.2-t.2.1)),
   decide (tilt (t.2.2-t.2.1)>tilt (15-t.2.2))]
def sameAt (x : Nat) (t : Nat × Nat × Nat) : Bool :=
  let s := sideTime t
  if x==t.1 then s[1]! == s[2]!
  else if x==t.2.1 then s[0]! == s[2]!
  else if x==t.2.2 then s[0]! == s[1]!
  else false
def sameCount (x : Nat) := (allFaces.filter (sameAt x)).length

set_option maxHeartbeats 1000000 in
theorem trueFlatLiftCounts :
    nodes.all (fun x => sameCount x==2)=true ∧
    (nodes.map sameCount).sum=28 ∧
    (nodes.map (fun x => degree x-sameCount x)).sum=44 ∧
    28%4=0 ∧ 44%4=0 := by decide +kernel

theorem compactSeedGapCleared :
    (606*200-7*1271 : Int)^2 > 313854*200^2 ∧
    (510050 : Int)*625 < 449423*729 ∧
    (898846 : Int)*1241^2*40^2 > (1010*40-2887)^2*1250^2 := by decide

#print axioms trueFlatLiftCounts
#print axioms compactSeedGapCleared
end LQG.SpinFoam.AnglePreparedIndependentArea

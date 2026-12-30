import LQG.SpinFoam.MatchedSpinOneDecoration

/- Two disjoint actual rank-one seam stars. Their original physical
theta routes factor for all four incoming/outgoing area patterns.
The complete positive Kraus coefficient proof is analytic. -/
namespace LQG.SpinFoam.MatchedTwoStarGeometry
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer
open LQG.SpinFoam.MatchedSpinOneDecoration

def star (x : Nat) := allEdges.filter (fun e => e.1==x && rank e.2==2)
def live (mask x : Nat) : Bool :=
  (x==4 && mask%2==1) || (x==8 && (mask/2)%2==1)
def activeEdges (mask : Nat) := allEdges.filter (fun e =>
  live mask e.1 && rank e.2==2)
def zeroFor (mask : Nat) := unmatched.filter (fun e =>
  !(activeEdges mask).contains e)
def keepVerts (mask : Nat) (vs : List Nat) :=
  vs.filter (fun x => !(live mask x))

def routing (mask : Nat) : Bool :=
  let z := zeroFor mask
  let boundary := keepVerts mask seamV
  reachOn z [3] == keepVerts mask nodes &&
  reachOn (z.filter (fun e => rEdges.contains e)) boundary ==
      keepVerts mask rVerts &&
  reachOn (z.filter (fun e => sEdges.contains e)) boundary ==
      keepVerts mask sVerts

set_option maxHeartbeats 1800000 in
theorem independentActualStars :
    star 4 = [(4,5),(4,6),(4,12)] ∧
    star 8 = [(8,9),(8,10),(8,12)] ∧
    swap01 4=4 ∧ swap01 8=8 ∧
    seamV.contains 4=true ∧ seamV.contains 8=true ∧
    (allFaces.filter (fun t => hasV t 4)).length=6 ∧
    (allFaces.filter (fun t => hasV t 8)).length=6 ∧
    allFaces.all (fun t => !(hasV t 4 && hasV t 8))=true ∧
    (List.range 4).all (fun m =>
      (activeEdges m).all (fun e => (activeEdges m).contains (permEdge e)) &&
      allFaces.all (fun t =>
        ((activeEdges m).filter (fun e => containsEdge e t)).length ==
        (if live m t.1 then 1 else 0))) = true ∧
    (List.range 4).all routing = true := by decide +kernel

/-- Twice the true macro decoration exponent: six theta factors
per active star, three face weights, one radial factor if changed. -/
def lowerPower2 (sameOn toggled : Nat) : Nat :=
  96 + 24*sameOn + 25*toggled

theorem twoRegionPowers :
    lowerPower2 0 0=96 ∧ lowerPower2 0 2=146 ∧
    lowerPower2 2 0=144 ∧ 146=2*73 := by decide

#print axioms independentActualStars
end LQG.SpinFoam.MatchedTwoStarGeometry

import LQG.SpinFoam.TwistedHalfBandSewing

/- Exact geometry of the cut-zero reflection sector and a true
   separated-h positive cap preparation within it. The infinite
   Hilbert-Schmidt CP and Schur-resolvent arguments are analytic. -/
namespace LQG.SpinFoam.CutZeroReflectionTransfer
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.TwistedHalfBandSewing

abbrev Path := Face × Face × Face

def growCut (vs : List Nat) : List Nat :=
  cutVertices.filter (fun x => vs.contains x ||
    cutEdges.any (fun e => (e.1==x && vs.contains e.2) ||
                             (e.2==x && vs.contains e.1)))
def cutDegree (t : Face) : Nat :=
  (cutEdges.filter (fun e => containsEdge e t)).length

def reprNew : List Path := [
  ((2,6,14),(2,6,7),(4,6,14)),
  ((4,5,7),(4,5,13),(4,6,7)),
  ((1,5,7),(1,3,7),(1,5,13)),
  ((2,3,11),(1,3,11),(2,3,7)) ]
def compPath (p : Path) : Path :=
  (compFace p.1,compFace p.2.1,compFace p.2.2)
def ps := reprNew ++ reprNew.map compPath
def cover := ps.flatMap (fun p => [p.1,p.2.1,p.2.2])
def shared (a b : Face) : List Edge :=
  allEdges.filter (fun e => containsEdge e a && containsEdge e b)
def act := ps.flatMap (fun p => shared p.1 p.2.1 ++ shared p.1 p.2.2)
def ina := allEdges.filter (fun e => !act.contains e)
def actDegree (t : Face) : Nat := (act.filter (fun e => containsEdge e t)).length
def growInactive (vs : List Nat) : List Nat :=
  nodes.filter (fun x => vs.contains x ||
    ina.any (fun e => (e.1==x && vs.contains e.2) ||
                        (e.2==x && vs.contains e.1)))
def rootBound (a b c : Int) : Bool :=
  decide (c<=a+b ∨ (c-a-b)^2<4*a*b)
def strictAreas (p : Path) : Bool :=
  let a := area16Scaled p.1
  let b := area16Scaled p.2.1
  let c := area16Scaled p.2.2
  decide (a>0 ∧ b>0 ∧ c>0) &&
    rootBound a b c && rootBound b c a && rootBound c a b

set_option maxHeartbeats 1200000 in
theorem connectedCutAndHalfColorCounts :
    (List.range 6).foldl (fun vs _ => growCut vs) [1]=cutVertices ∧
    cutVertices.length=6 ∧ cutEdges.length=6 ∧
    rEdges.length-cutEdges.length=15 ∧ sEdges.length-cutEdges.length=15 ∧
    (allFaces.filter (fun t => cutDegree t==1)).length=12 ∧
    (allFaces.filter (fun t => cutDegree t==0)).length=12 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem genuineSeparatedCutZeroCover :
    reprNew.all (fun p => inR p.1 && inR p.2.1 && inR p.2.2)=true ∧
    ps.length=8 ∧ cover.length=24 ∧ cover.eraseDups.length=24 ∧
    allFaces.all (fun t => cover.contains t)=true ∧
    act.length=16 ∧ act.eraseDups.length=16 ∧
    cutEdges.all (fun e => !act.contains e)=true ∧
    ps.all (fun p => (shared p.1 p.2.1).length==1 &&
      (shared p.1 p.2.2).length==1 &&
      actDegree p.1==2 && actDegree p.2.1==1 &&
      actDegree p.2.2==1)=true ∧
    (List.range 13).foldl (fun vs _ => growInactive vs) [1]=nodes ∧
    ps.all strictAreas=true := by decide +kernel

theorem scales :
    6%2=0 ∧ 16*5+8*10-2*16=2*64 ∧ 30+12=42 := by decide

#print axioms genuineSeparatedCutZeroCover
end LQG.SpinFoam.CutZeroReflectionTransfer

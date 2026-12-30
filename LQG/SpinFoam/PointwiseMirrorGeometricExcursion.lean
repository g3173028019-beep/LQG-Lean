import LQG.SpinFoam.PointwiseMirrorFullTransfer

/- Actual doubly marked fixed-seam Wilson excitations. Every inspected
   half interior radius is forced by the true inactive graph. -/
namespace LQG.SpinFoam.PointwiseMirrorGeometricExcursion
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer

def marks : List Nat := [3,12]
def atMark (x : Nat) (e : Nat × Nat) : Bool :=
  e.1==x || e.2==x
def isMarked (e : Nat × Nat) : Bool := marks.any (fun x => atMark x e)
def lowEdges := rEdges.filter (fun e => !isMarked e && !matched.contains e)
def lowVerts := rVerts.filter (fun x => !marks.contains x)
def advance (vs : List Nat) : List Nat :=
  lowVerts.filter (fun x => vs.contains x ||
    lowEdges.any (fun e => (e.1==x && vs.contains e.2) ||
                            (e.2==x && vs.contains e.1)))

set_option maxHeartbeats 1000000 in
theorem exactDoubleExcursionRouting :
    marks.all (fun x => seamV.contains x && rank x==2 && swap01 x==x)=true ∧
    (rFaces.filter (fun t => hasV t 3)).length=2 ∧
    (rFaces.filter (fun t => hasV t 12)).length=2 ∧
    (rFaces.filter (fun t => hasV t 3 && hasV t 12)).isEmpty=true ∧
    (rFaces.filter (fun t => !(hasV t 3) && !(hasV t 12))).length=8 ∧
    marks.all (fun x => (rEdges.filter (atMark x)).length==3 &&
      (seamE.filter (atMark x)).length==2 &&
      (allEdges.filter (atMark x)).length==4)=true ∧
    (rEdges.filter (fun e => matched.contains e && isMarked e)).isEmpty=true ∧
    lowEdges.length=8 ∧
    (List.range 10).foldl (fun vs _ => advance vs) seamExtreme=lowVerts
      := by decide +kernel

theorem actualWeightPowers :
    12*5-2*6=48 ∧ 2*5-3=7 ∧ 2*48=96 ∧ 2*7=14 ∧ 14-1=13 := by decide

#print axioms exactDoubleExcursionRouting
end LQG.SpinFoam.PointwiseMirrorGeometricExcursion

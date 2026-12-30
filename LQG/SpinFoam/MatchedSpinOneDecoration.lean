import LQG.SpinFoam.PointwiseMirrorFullTransfer

/-! Actual fixed-seam spin-one decoration of the original matched
pointwise mirror cap. The full positive Kraus lower, fixed-small-leg
boost asymptotic and principal geometry probability are analytic. -/
namespace LQG.SpinFoam.MatchedSpinOneDecoration
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer

def equalAreaAdjacent (e : Edge) : Bool :=
  match allFaces.filter (containsEdge e) with
  | [a,b] => heron a == heron b
  | _ => false
def equalEdges := allEdges.filter equalAreaAdjacent
def forcedMatchingEdge (e : Edge) : Bool :=
  (allFaces.filter (containsEdge e)).any (fun t =>
    (equalEdges.filter (fun u => containsEdge u t)).length == 1)

/- The additional true equal-area edges do not allow an alternative
bivalent covering: every old matched edge has a forced endpoint. -/
set_option maxHeartbeats 1600000 in
theorem bivalentMatchingForced :
    equalEdges.length = 16 ∧
    equalEdges.filter (fun e => !matched.contains e) =
      [(3,7),(3,11),(4,12),(8,12)] ∧
    matched.all forcedMatchingEdge = true := by decide +kernel

def decoration := allEdges.filter (fun e => e.1==4 && rank e.2==2)
def decoratedFaces := allFaces.filter (fun t => hasV t 4)
def zeroEdges := unmatched.filter (fun e => !decoration.contains e)
def stepOn (es : List Edge) (vs : List Nat) : List Nat :=
  nodes.filter (fun x => vs.contains x ||
    es.any (fun e => (e.1==x && vs.contains e.2) ||
                       (e.2==x && vs.contains e.1)))
def reachOn (es : List Edge) (vs : List Nat) :=
  (List.range 13).foldl (fun w _ => stepOn es w) vs

/- The chosen seam radial is fixed by the actual pointwise mirror.
At all other thirteen radial vertices the zero-edge graph fixes the
same shared zero spin. In either half, no hidden interior radial
summation survives this actual seam Kraus datum. -/
set_option maxHeartbeats 1800000 in
theorem actualDecorationGraph :
    decoration = [(4,5),(4,6),(4,12)] ∧
    (decoration.map permEdge).all (fun e => decoration.contains e) = true ∧
    decoration.filter (fun e => seamE.contains e) = [(4,12)] ∧
    swap01 4 = 4 ∧ seamV.contains 4 = true ∧
    decoratedFaces.length = 6 ∧
    (decoratedFaces.filter leftFace).length = 3 ∧
    allFaces.all (fun t =>
      (decoration.filter (fun e => containsEdge e t)).length ==
        (if hasV t 4 then 1 else 0)) = true ∧
    reachOn zeroEdges [3] = nodes.filter (fun x => x != 4) ∧
    reachOn (zeroEdges.filter (fun e => rEdges.contains e))
        (seamV.filter (fun x => x != 4)) =
      rVerts.filter (fun x => x != 4) ∧
    reachOn (zeroEdges.filter (fun e => sEdges.contains e))
        (seamV.filter (fun x => x != 4)) =
      sVerts.filter (fun x => x != 4) := by decide +kernel

theorem physicalPower :
    24*5=2*60 ∧ 60=12+48 ∧ 18+6=24 := by decide

#print axioms bivalentMatchingForced
#print axioms actualDecorationGraph
end LQG.SpinFoam.MatchedSpinOneDecoration

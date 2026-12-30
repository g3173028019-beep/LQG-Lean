import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Exact real disk cut, reflected seam, connected low-spin part and
   strict-gluing witness exponent in the genuine 24-cell link. -/
namespace LQG.SpinFoam.TwistedHalfBandSewing
open LQG.SpinFoam.GrowingMatchedEquatorReturn

abbrev Face := Nat × Nat × Nat
abbrev Edge := Nat × Nat

def compFace (t : Face) : Face := (15-t.2.2,15-t.2.1,15-t.1)
def compEdge (e : Edge) : Edge := (15-e.2,15-e.1)
def inR (t : Face) : Bool := [3,5,6].contains t.2.1
def rFaces := allFaces.filter inR
def sFaces := allFaces.filter (fun t => !inR t)
def hasVertex (t : Face) (x : Nat) : Bool :=
  t.1==x || t.2.1==x || t.2.2==x
def rVertices := nodes.filter (fun x => rFaces.any (fun t => hasVertex t x))
def sVertices := nodes.filter (fun x => sFaces.any (fun t => hasVertex t x))
def rEdges := allEdges.filter (fun e => rFaces.any (containsEdge e))
def sEdges := allEdges.filter (fun e => sFaces.any (containsEdge e))
def cutVertices := rVertices.filter (fun x => sVertices.contains x)
def cutEdges := rEdges.filter (fun e => sEdges.contains e)
def rInterior := rVertices.filter (fun x => !cutVertices.contains x)
def cycle : List Nat := [1,11,2,14,4,13]
def ordered (x y : Nat) : Edge := (min x y,max x y)
def ringEdges : List Edge :=
  (List.range 6).map (fun i => ordered (cycle[i]!) (cycle[(i+1)%6]!))
def rDegree (x : Nat) : Nat := (rFaces.filter (fun t => hasVertex t x)).length
def doubleDegrees : List Nat :=
  (cutVertices.map (fun x => 2*rDegree x)) ++
  (rInterior.map rDegree) ++ (rInterior.map rDegree)

set_option maxHeartbeats 1200000 in
theorem exactDiskSeam :
    rFaces.length=12 ∧ sFaces.length=12 ∧
    rVertices.length=10 ∧ rEdges.length=21 ∧
    cutVertices=[1,2,4,11,13,14] ∧ rInterior=[3,5,6,7] ∧
    cutEdges.length=6 ∧ ringEdges.all (fun e => cutEdges.contains e)=true ∧
    (cycle.map (fun x => 15-x))=(cycle.drop 3 ++ cycle.take 3) ∧
    rFaces.all (fun t => sFaces.contains (compFace t))=true ∧
    cutEdges.all (fun e => cutEdges.contains (compEdge e) && !(compEdge e==e))=true ∧
    rEdges.all (fun e => !cutVertices.contains e.1 ||
      !cutVertices.contains e.2 || cutEdges.contains e)=true ∧
    (doubleDegrees.filter (·==8)).length=3 ∧
    (doubleDegrees.filter (·==6)).length=2 ∧
    (doubleDegrees.filter (·==4)).length=9 := by decide +kernel

def high (x : Nat) : Bool := [11,13,14].contains x
def activeR := rEdges.filter (fun e => high e.1 != high e.2)
def inactiveR := rEdges.filter (fun e => !activeR.contains e)
def growLow (vs : List Nat) : List Nat :=
  rVertices.filter (fun x => vs.contains x ||
    inactiveR.any (fun e => (e.1==x && vs.contains e.2) ||
                            (e.2==x && vs.contains e.1)))
def highCount (t : Face) : Nat :=
  ([t.1,t.2.1,t.2.2].filter high).length

set_option maxHeartbeats 1000000 in
theorem strictWitnessRouting :
    activeR.length=9 ∧ cutEdges.all (fun e => activeR.contains e)=true ∧
    ((activeR ++ activeR.map compEdge).eraseDups).length=12 ∧
    (List.range 10).foldl (fun vs _ => growLow vs) [1,2,4] =
      rVertices.filter (fun x => !high x) ∧
    inactiveR.all (fun e => !high e.1 && !high e.2)=true ∧
    (rFaces.filter (fun t => highCount t==0)).length=6 ∧
    (rFaces.filter (fun t => highCount t==1)).length=6 := by decide +kernel

theorem halfAndDeficitExponents :
    12*5-2*4-6=46 ∧ 2*6*5-3=57 ∧
    6*(5+8)-2*4-3=67 ∧ 67-57=10 ∧ 57-12=45 := by decide

#print axioms exactDiskSeam
end LQG.SpinFoam.TwistedHalfBandSewing

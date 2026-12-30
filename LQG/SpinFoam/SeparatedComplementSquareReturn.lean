import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Exact incidence for the complementary square channel at growing
   separated punctures. The positive Gram and modified-connection
   mean-value arguments are analytical in the companion. -/
namespace LQG.SpinFoam.SeparatedComplementSquareReturn
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def extremes : List Nat := nodes.filter (fun x => rank x==1 || rank x==3)
def middles : List Nat := nodes.filter (fun x => rank x==2)
def representatives : List Nat := middles.filter (fun x => x<15-x)
def compEdge (e : Nat × Nat) : Nat × Nat := (15-e.2,15-e.1)
def compFace (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (15-t.2.2,15-t.2.1,15-t.1)
def square (y : Nat) : List (Nat × Nat × Nat) :=
  allFaces.filter (fun t => t.2.1==y)
def rowOne (y : Nat) : Nat :=
  (nodes.filter (fun x => rank x==1 && inc x y)).headD 0
def expandExtreme (vs : List Nat) : List Nat :=
  extremes.filter (fun x => vs.contains x ||
    matched.any (fun e => (e.1==x && vs.contains e.2) ||
                          (e.2==x && vs.contains e.1)))

def midpoint (e : Nat × Nat) : Nat :=
  if rank e.1==2 then e.1 else e.2

def onRepresentative (e : Nat × Nat) : Nat × Nat :=
  let y := midpoint e
  if y<15-y then e else compEdge e

def active (left : Bool) (e : Nat × Nat) : Bool :=
  if matched.contains e then false else
    let q := onRepresentative e
    if rank q.1==2 then true else
      if left then q.1!=rowOne q.2 else q.1==rowOne q.2

def thetaPattern (t : Nat × Nat × Nat) : Bool :=
  let c := (t.1,t.2.2)
  let d := (t.1,t.2.1)
  let e := (t.2.1,t.2.2)
  !active true c && !active false c &&
    ((active true d && active false d && (active true e != active false e)) ||
     (active true e && active false e && (active true d != active false d)))

set_option maxHeartbeats 1200000 in
theorem genuineSquaresAndComplement :
    extremes.length=8 ∧ middles.length=6 ∧ representatives.length=3 ∧
    (List.range 8).foldl (fun vs _ => expandExtreme vs) [1]=extremes ∧
    middles.all (fun y => (square y).length==4 && degree y==4)=true ∧
    extremes.all (fun x => degree x==6)=true ∧
    allFaces.all (fun t => allFaces.contains (compFace t) &&
      !(compFace t==t) && compFace (compFace t)==t)=true ∧
    allEdges.all (fun e => active true e==active true (compEdge e) &&
      active false e==active false (compEdge e))=true ∧
    allFaces.all thetaPattern=true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem supportAndOrientation :
    (allEdges.filter (active true)).length=18 ∧
    (allEdges.filter (active false)).length=18 ∧
    (allEdges.filter (fun e => active true e && active false e)).length=12 ∧
    (allEdges.filter (fun e => active true e || active false e)).length=24 ∧
    (extremes.map (fun x => degree x/2)).sum=24 ∧
    middles.all (fun y => degree y/2%2==0)=true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem referenceAreaGap :
    allFaces.all (fun t => decide
      (7269600 <= area16Scaled t ∧ area16Scaled t <= 52962000))=true ∧
    (52962000 : Int) < 9*7269600 := by decide +kernel

theorem overlapBounds (lo hi a b c d : Int)
    (ha : lo<=a ∧ a<=hi) (hb : lo<=b ∧ b<=hi)
    (hc : lo<=c ∧ c<=hi) (hd : lo<=d ∧ d<=hi) :
    a-c<=hi-lo ∧ c-a<=hi-lo ∧ b-d<=hi-lo ∧ d-b<=hi-lo ∧
    2*lo<=a+c ∧ 2*lo<=b+d := by omega

theorem exponentAccounting :
    24*11=264 ∧ 18+6=24 ∧ 264-2*24=2*108 := by decide

#print axioms genuineSquaresAndComplement
#print axioms supportAndOrientation
end LQG.SpinFoam.SeparatedComplementSquareReturn

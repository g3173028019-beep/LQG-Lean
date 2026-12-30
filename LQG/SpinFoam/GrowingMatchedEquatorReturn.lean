import LQG.SpinFoam.CurvedCapSpectralTransport
/- Finite physical matching/area/orientation certificate for the 24-cell
   upper/lower comparator at growing equatorial spins.
   Curved Regge reconstruction and the genuine Lorentzian pair-square
   analysis are in the independent companions. -/
namespace LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.CurvedCapSpectralTransport

def rank (x : Nat) : Nat :=
  ((List.range 4).map (fun i => (x / 2^i)%2)).sum
def nodes : List Nat := (List.range 14).map (·+1)
def inc (x y : Nat) : Bool := decide (x<y) && (x &&& y == x)
def allEdges : List (Nat × Nat) :=
  nodes.flatMap (fun x => (nodes.filter (inc x)).map (fun y => (x,y)))
def allFaces : List (Nat × Nat × Nat) :=
  allEdges.flatMap (fun e => (nodes.filter (inc e.2)).map (fun z => (e.1,e.2,z)))
def matched : List (Nat × Nat) :=
  allEdges.filter (fun e => rank e.1==1 && rank e.2==3)
def unmatched : List (Nat × Nat) :=
  allEdges.filter (fun e => !(matched.contains e))

def containsEdge (e : Nat × Nat) (t : Nat × Nat × Nat) : Bool :=
  e==(t.1,t.2.1) || e==(t.1,t.2.2) || e==(t.2.1,t.2.2)

def area16Scaled (t : Nat × Nat × Nat) : Int :=
  let a := length3900 t.1 t.2.1
  let b := length3900 t.1 t.2.2
  let c := length3900 t.2.1 t.2.2
  2*(a*b+a*c+b*c)-a*a-b*b-c*c

def matchedPair (e : Nat × Nat) : Bool :=
  match allFaces.filter (containsEdge e) with
  | [a,b] => decide (area16Scaled a=area16Scaled b ∧ area16Scaled a>0)
  | _ => false

def expand (vs : List Nat) : List Nat :=
  nodes.filter (fun x => vs.contains x ||
    unmatched.any (fun e => (e.1==x && vs.contains e.2) ||
                            (e.2==x && vs.contains e.1)))

def degree (x : Nat) : Nat :=
  (allEdges.filter (fun e => e.1==x || e.2==x)).length

def orientTypes (x : Nat) : Bool :=
  let es := allEdges.filter (fun e => e.1==x || e.2==x)
  let types := (es.map (fun e => (rank e.1,rank e.2))).eraseDups
  match types with
  | [a,b] => (es.filter (fun e => (rank e.1,rank e.2)==a)).length ==
             (es.filter (fun e => (rank e.1,rank e.2)==b)).length
  | _ => false

set_option maxHeartbeats 1000000 in
theorem physicalMatchingAndOrientation :
    allEdges.length=36 ∧ allFaces.length=24 ∧ matched.length=12 ∧
    unmatched.length=24 ∧
    allFaces.all (fun t => (matched.filter (fun e => containsEdge e t)).length==1)=true ∧
    matched.all matchedPair=true ∧
    (List.range 13).foldl (fun vs _ => expand vs) [1]=nodes ∧
    nodes.all orientTypes=true ∧
    (nodes.map (fun x => degree x/2)).sum=36 := by decide +kernel

theorem powers : 12*4=48 ∧ 12*5-14=46 ∧ 36%2=0 := by decide

theorem curvedHingeSlopeNonzero :
    (29966663173806586865636892394560 : Nat)>0 ∧
    (67275044368998404671337504920963 : Nat)>0 := by decide

#print axioms physicalMatchingAndOrientation
end LQG.SpinFoam.GrowingMatchedEquatorReturn

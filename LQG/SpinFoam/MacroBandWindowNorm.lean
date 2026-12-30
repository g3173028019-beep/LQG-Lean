import Lean
/- Exact finite shell score of the all-five-tag 24-cell physical band.
   This is only the link incidence and cleared combinatorial arithmetic;
   the integrated Lorentzian operator and the layer-cake estimate are
   the separate analytic arguments in the companion note. -/
namespace LQG.SpinFoam.MacroBandWindowNorm

def nodes : List Nat := (List.range 14).map (·+1)
def edgeOK (x y : Nat) : Bool := decide (x<y) && (x &&& y == x)
def edges : List (Nat × Nat) :=
  nodes.flatMap (fun x => (nodes.filter (edgeOK x)).map (fun y => (x,y)))
def faces : List (Nat × Nat × Nat) :=
  edges.flatMap (fun e => (nodes.filter (edgeOK e.2)).map (fun z => (e.1,e.2,z)))
def low : List Nat := [1,2,4,8]
def mid : List Nat := [3,5,6,9,10,12]
def high : List Nat := [7,11,13,14]

def degree (x : Nat) : Nat :=
  (edges.filter (fun e => e.1==x || e.2==x)).length

theorem actualLink :
    edges.length=36 ∧ faces.length=24 ∧
    nodes.all (fun x => degree x == (if mid.contains x then 4 else 6))=true ∧
    faces.all (fun f => low.contains f.1 && mid.contains f.2.1 &&
      high.contains f.2.2)=true ∧
    mid.all (fun x => (faces.filter (fun f => f.2.1==x)).length==4)=true :=
  by decide +kernel

def chooseSmall (n k : Nat) : Nat :=
  if k=0 then 1 else if k=1 then n else if k=2 then n*(n-1)/2 else 0

def zeroMiddle (p q r : Nat) : Nat :=
  if r=0 ∧ p≤2 ∧ q≤2 then chooseSmall (4-p-q) (2-q) else 0

def valid (p q r : Nat) : Bool := decide (r≤p ∧ r≤q ∧ p+q-r≤4)
def reducedScore (p q r : Nat) : Int :=
  36*(Int.ofNat p+Int.ofNat q) -
    22*(Int.ofNat p*Int.ofNat q-Int.ofNat r) + 16*Int.ofNat (zeroMiddle p q r)

theorem reducedFiniteMaximum :
  ((List.range 5).all (fun p => (List.range 5).all (fun q =>
    (List.range 5).all (fun r => !(valid p q r) || decide (reducedScore p q r≤144)))))=true ∧
  reducedScore 4 0 0=144 ∧ reducedScore 0 4 0=144 :=
  by decide +kernel

theorem clearedValenceGain :
    12*6+6*6/2-48=42 ∧ 12*4+10*4/2-48=20 ∧
    408+144=552 ∧ 552/24=23 ∧ 2*12-23=1 := by decide

#print axioms actualLink
#print axioms reducedFiniteMaximum
end LQG.SpinFoam.MacroBandWindowNorm

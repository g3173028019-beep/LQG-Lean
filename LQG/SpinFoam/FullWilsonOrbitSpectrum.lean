import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Actual four-valent Wilson-star orbit on the 24-cell link, and its
   three mutually orthogonal geometric isotypic projections.
   The ordinary full-amplitude spectral estimates are in the companion. -/
namespace LQG.SpinFoam.FullWilsonOrbitSpectrum
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def fourStars : List Nat := nodes.filter (fun x => rank x==2)
def starContains (x : Nat) (t : Nat × Nat × Nat) : Bool :=
  t.1==x || t.2.1==x || t.2.2==x
def starEdge (x : Nat) (e : Nat × Nat) : Bool :=
  e.1==x || e.2==x
def pairs : List (Nat × Nat) :=
  fourStars.flatMap (fun x => (fourStars.filter (fun y => x<y)).map (fun y => (x,y)))
def remainder (x y : Nat) : List Nat :=
  nodes.filter (fun z => !(z==x) && !(z==y))
def inactive (x y : Nat) : List (Nat × Nat) :=
  allEdges.filter (fun e => !starEdge x e && !starEdge y e)
def step (x y : Nat) (vs : List Nat) : List Nat :=
  (remainder x y).filter (fun z =>
    vs.contains z || (inactive x y).any (fun e =>
      (e.1==z && vs.contains e.2) || (e.2==z && vs.contains e.1)))
def topology (p : Nat × Nat) : Bool :=
  let x := p.1
  let y := p.2
  (allFaces.filter (starContains x)).length==4 &&
  (allFaces.filter (starContains y)).length==4 &&
  (allFaces.filter (fun t => starContains x t && starContains y t)).isEmpty &&
  (allFaces.filter (fun t => !starContains x t && !starContains y t)).length==16 &&
  (allEdges.filter (starEdge x)).length==4 &&
  (allEdges.filter (starEdge y)).length==4 &&
  (allEdges.filter (fun e => starEdge x e && starEdge y e)).isEmpty &&
  (inactive x y).length==28 &&
  (remainder x y).length==12 &&
  ((List.range 12).foldl (fun vs _ => step x y vs) [1])==remainder x y

set_option maxHeartbeats 1200000 in
theorem disjointPhysicalStars :
    fourStars=[3,5,6,9,10,12] ∧ pairs.length=15 ∧
    pairs.all topology=true := by decide +kernel

def swapBits (x a b : Nat) : Nat :=
  x - ((x / 2^a)%2)*2^a - ((x / 2^b)%2)*2^b
    + ((x / 2^a)%2)*2^b + ((x / 2^b)%2)*2^a
def permFace (a b : Nat) (t : Nat × Nat × Nat) :=
  (swapBits t.1 a b,swapBits t.2.1 a b,swapBits t.2.2 a b)
def permEdge (a b : Nat) (e : Nat × Nat) :=
  (swapBits e.1 a b,swapBits e.2 a b)
def generator (i : Nat) : Bool :=
  nodes.all (fun x => nodes.contains (swapBits x i (i+1)) &&
    rank (swapBits x i (i+1))==rank x &&
    swapBits (15-x) i (i+1)==15-swapBits x i (i+1)) &&
  allEdges.all (fun e => allEdges.contains (permEdge i (i+1) e)) &&
  allFaces.all (fun t => allFaces.contains (permFace i (i+1) t))

set_option maxHeartbeats 1000000 in
theorem rankOrderedCoordinateSymmetry :
    (List.range 3).all generator=true := by decide +kernel

def delta (a b : Nat) : Int := if a==b then 1 else 0
def proj (p a b : Nat) : Int :=
  if p==0 then 1
  else if p==2 then 3*(delta a b+delta a (15-b))-1
  else 3*(delta a b-delta a (15-b))
def dims : List Nat := [0,2,3]
def matrixProduct (p q a b : Nat) : Int :=
  (fourStars.map (fun c => proj p a c*proj q c b)).sum
def traceProj (p : Nat) : Int :=
  (fourStars.map (fun a => proj p a a)).sum
def projectionIdentity (p q : Nat) : Bool :=
  fourStars.all (fun a => fourStars.all (fun b =>
    matrixProduct p q a b==(if p==q then 6*proj p a b else 0)))
def resolve (a b : Nat) : Bool :=
  ((dims.map (fun p => proj p a b)).sum==6*delta a b)

set_option maxHeartbeats 1200000 in
theorem geometricOrbitProjections :
    traceProj 0=6 ∧ traceProj 2=12 ∧ traceProj 3=18 ∧
    dims.all (fun p => dims.all (projectionIdentity p))=true ∧
    fourStars.all (fun a => fourStars.all (resolve a))=true := by decide +kernel

theorem spinSumPowers :
    (12+2+16-40 : Int) = -10 ∧
    (14-40 : Int) = -26 ∧
    (2-20+4 : Int) = -14 ∧
    (4-16 : Int) = -12 ∧
    (12+2+8-40 : Int) = -18 ∧
    (1-10+2 : Int) = -7 := by decide

#print axioms disjointPhysicalStars
#print axioms geometricOrbitProjections
end LQG.SpinFoam.FullWilsonOrbitSpectrum

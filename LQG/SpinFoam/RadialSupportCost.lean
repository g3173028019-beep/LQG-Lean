import Std

/- Finite support theorem for actual SU(2) intertwiners on the 14-vertex
   link, not a positivity theorem for the Lorentzian vertex sum. -/
namespace LQG.SpinFoam.RadialSupportCost
abbrev E := Nat × Nat
abbrev F := Nat × Nat × Nat
def vs := (List.range 14).map (·+1)
def inc (a b : Nat) := decide (a<b) && ((a &&& b)==a)
def es : List E := vs.flatMap fun a => (vs.filter (inc a)).map fun b => (a,b)
def fs : List F := es.flatMap fun e => (vs.filter (inc e.2)).map fun c => (e.1,e.2,c)
def twiceDual : List (E × Nat) :=
  [((1,5),1),((1,7),1),((5,7),1),((8,10),1),((8,14),1),((10,14),1),
   ((2,6),2),((9,13),2),((3,11),2),((4,12),2)]
def loadAt (x : Nat) := ((twiceDual.filter (fun z => z.1.1==x || z.1.2==x)).map Prod.snd).sum
def chains : List (List Nat) :=
  [[1,3,7],[2,6,14],[4,12,13],[8,9,11],[5],[10]]
def chain (l : List Nat) := l.all fun a => l.all fun b => a==b || inc a b || inc b a
theorem dualAndCover :
    es.length=36 ∧ fs.length=24 ∧
    vs.all (fun x => loadAt x==2) = true ∧
    twiceDual.all (fun z => es.contains z.1) = true ∧
    chains.length=6 ∧ chains.all chain = true ∧
    vs.all (fun x => (chains.filter (fun l => l.contains x)).length==1) = true := by decide

def spent (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s+1 => spent r s + r s
theorem radialGaussTelescope (m x y : Nat → Nat)
    (fwd : ∀ s, m (s+1) ≤ m s+x s+y s)
    (rev : ∀ s, m s ≤ m (s+1)+x s+y s) (k : Nat) :
    m k ≤ m 0+spent x k+spent y k ∧ m 0 ≤ m k+spent x k+spent y k := by
  induction k with
  | zero => simp [spent]
  | succ k ih =>
    have f := fwd k
    have g := rev k
    simp only [spent]
    omega

def total14 (r : Nat → Nat) := r 1+r 2+r 3+r 4+r 5+r 6+r 7+r 8+r 9+r 10+r 11+r 12+r 13+r 14
def twiceCost (d : E → Nat) :=
    d (1,5)+d (1,7)+d (5,7)+d (8,10)+d (8,14)+d (10,14)+
    2*d (2,6)+2*d (9,13)+2*d (3,11)+2*d (4,12)
theorem projectedLowerBound (r : Nat → Nat) (d : E → Nat)
    (h : ∀ x y, inc x y = true → d (x,y) ≤ r x+r y) :
    twiceCost d ≤ 2*total14 r := by
  have h0 := h 1 5 (by decide)
  have h1 := h 1 7 (by decide)
  have h2 := h 5 7 (by decide)
  have h3 := h 8 10 (by decide)
  have h4 := h 8 14 (by decide)
  have h5 := h 10 14 (by decide)
  have h6 := h 2 6 (by decide)
  have h7 := h 9 13 (by decide)
  have h8 := h 3 11 (by decide)
  have h9 := h 4 12 (by decide)
  unfold twiceCost total14
  omega

/-- Bitsets of the actual root paths, and fillings by actual triangle
    boundaries for each non-tree edge. The identity proves closed parity
    data on every cap triangle have a global vertex-potential solution. -/
def rootPaths : List Nat := [0,65,1,16386,2,4194308,4,16777224,8,4294967312,16,17179869216,32,2113]
def fillings : List Nat := [0,0,0,0,0,0,0,321,65,1154,130,0,1,2,0,20484,4100,73736,8200,54085,4,8,0,833,0,1310736,262160,4718624,524320,3411090,16,32,0,3202,0,258893]
def edgeBit (e : E) : Nat := 1 <<< es.idxOf e
def triBoundary (f : F) : Nat :=
  edgeBit (f.1,f.2.1) ^^^ edgeBit (f.1,f.2.2) ^^^ edgeBit (f.2.1,f.2.2)
def flagBoundaries : List Nat := fs.map triBoundary
def fill (t : Nat) := (List.range 24).foldl (fun n j =>
  if t.testBit j then n ^^^ flagBoundaries.getD j 0 else n) 0
def fundamental (e : E) := edgeBit e ^^^ rootPaths.getD (e.1-1) 0 ^^^ rootPaths.getD (e.2-1) 0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exactPhysicalParity :
    rootPaths.length=14 ∧ fillings.length=36 ∧
    (List.range 36).all (fun i =>
       fill (fillings.getD i 0) == fundamental (es.getD i (0,0)))=true := by decide

#print axioms radialGaussTelescope
#print axioms exactPhysicalParity
end LQG.SpinFoam.RadialSupportCost

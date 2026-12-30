import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Exact adjacency and rank-preserving reflection for a true outgoing
   vacuum two-vertex multi-color family. Lorentz integration and the
   unequal-spin Gram estimate are proved analytically. -/
namespace LQG.SpinFoam.AdjacentMulticolorVacuum
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def x : Nat := 1
def y : Nat := 3
def other := nodes.filter (fun v => !(v==x) && !(v==y))
def touches (v : Nat) (e : Nat × Nat) : Bool := e.1==v || e.2==v
def restEdges := allEdges.filter (fun e => !touches x e && !touches y e)
def growRest (vs : List Nat) : List Nat :=
  other.filter (fun u => vs.contains u || restEdges.any (fun e =>
    (e.1==u && vs.contains e.2) || (e.2==u && vs.contains e.1)))
def has (v : Nat) (t : Nat × Nat × Nat) : Bool :=
  t.1==v || t.2.1==v || t.2.2==v

def swapBits (v : Nat) : Nat := (v%4)+8*((v/4)%2)+4*((v/8)%2)
def swapFace (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (swapBits t.1,swapBits t.2.1,swapBits t.2.2)

set_option maxHeartbeats 1200000 in
theorem exactAdjacentGraphAndReflection :
    allEdges.contains (x,y)=true ∧
    (List.range 12).foldl (fun vs _ => growRest vs) [2]=other ∧
    other.length=12 ∧ swapBits x=x ∧ swapBits y=y ∧
    allFaces.all (fun t => allFaces.contains (swapFace t) &&
      !(swapFace t==t) && swapFace (swapFace t)==t)=true ∧
    (allEdges.filter (fun e => touches x e && !touches y e)).length=5 ∧
    (allEdges.filter (fun e => touches y e && !touches x e)).length=3 ∧
    (allFaces.filter (fun t => has x t && !has y t)).length=4 ∧
    (allFaces.filter (fun t => has y t && !has x t)).length=2 ∧
    (allFaces.filter (fun t => has x t && has y t)).length=2 ∧
    (allFaces.filter (fun t => !has x t && !has y t)).length=16 := by decide +kernel

theorem triangleMargin (A B C : Int)
    (hB : 0<B) (hA : 2*B<=A)
    (h1 : 2*(C-A)<=B) (h2 : 2*(A-C)<=B) :
    B<=2*(A+B-C) ∧ B<=2*(C+B-A) ∧ B<=2*(A+C-B) := by omega

theorem powers :
    20+10-6-2=2*11 ∧ 10+10-3-2=15 ∧
    2*11-1=21 ∧ 15-2=13 ∧ 36%2=0 := by decide

#print axioms exactAdjacentGraphAndReflection
end LQG.SpinFoam.AdjacentMulticolorVacuum

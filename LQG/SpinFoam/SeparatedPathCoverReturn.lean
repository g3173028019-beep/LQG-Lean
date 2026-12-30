import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Actual complement-paired three-cell path cover, with strict physical
   area triangle witnesses and full radial reduction. The positive
   Lorentzian triangle/theta bounds are in the analytical companions. -/
namespace LQG.SpinFoam.SeparatedPathCoverReturn
open LQG.SpinFoam.GrowingMatchedEquatorReturn

abbrev Face := Nat × Nat × Nat
abbrev Edge := Nat × Nat
abbrev Path := Face × Face × Face

def compEdge (e : Edge) : Edge := (15-e.2,15-e.1)
def compFace (t : Face) : Face := (15-t.2.2,15-t.2.1,15-t.1)
def compPath (p : Path) : Path :=
  (compFace p.1,compFace p.2.1,compFace p.2.2)

def representatives : List Path := [
  ((1,9,11),(8,9,11),(1,9,13)),
  ((2,3,7),(2,6,7),(1,3,7)),
  ((2,3,11),(2,10,11),(1,3,11)),
  ((1,5,7),(1,5,13),(4,5,7)) ]

def paths : List Path := representatives ++ representatives.map compPath
def cover : List Face := paths.flatMap (fun p => [p.1,p.2.1,p.2.2])
def shared (a b : Face) : List Edge :=
  allEdges.filter (fun e => containsEdge e a && containsEdge e b)
def active : List Edge := paths.flatMap
  (fun p => shared p.1 p.2.1 ++ shared p.1 p.2.2)
def inactive : List Edge := allEdges.filter (fun e => !active.contains e)
def activeDegree (t : Face) : Nat := (active.filter (fun e => containsEdge e t)).length
def expandInactive (vs : List Nat) : List Nat :=
  nodes.filter (fun x => vs.contains x ||
    inactive.any (fun e => (e.1==x && vs.contains e.2) ||
                              (e.2==x && vs.contains e.1)))

def rootIneq (a b c : Int) : Bool :=
  decide (c<=a+b ∨ (c-a-b)^2<4*a*b)
def strictAreas (p : Path) : Bool :=
  let a := area16Scaled p.1
  let b := area16Scaled p.2.1
  let c := area16Scaled p.2.2
  decide (a>0 ∧ b>0 ∧ c>0) &&
    rootIneq a b c && rootIneq b c a && rootIneq c a b

set_option maxHeartbeats 1500000 in
theorem exactCoverAndInactiveConnectivity :
    paths.length=8 ∧ cover.length=24 ∧ cover.eraseDups.length=24 ∧
    allFaces.all (fun t => cover.contains t)=true ∧
    paths.all (fun p => (shared p.1 p.2.1).length==1 &&
      (shared p.1 p.2.2).length==1 &&
      activeDegree p.1==2 && activeDegree p.2.1==1 &&
      activeDegree p.2.2==1)=true ∧
    active.length=16 ∧ active.eraseDups.length=16 ∧ inactive.length=20 ∧
    active.all (fun e => active.contains (compEdge e))=true ∧
    (List.range 13).foldl (fun vs _ => expandInactive vs) [1]=nodes ∧
    paths.all strictAreas=true := by decide +kernel

theorem exponentAndParity :
    8*2=16 ∧ 16*5+8*11-2*16=2*68 ∧
    3*3-2*2=5 ∧ (3+5)%2=0 ∧ 36%2=0 := by decide

#print axioms exactCoverAndInactiveConnectivity
end LQG.SpinFoam.SeparatedPathCoverReturn

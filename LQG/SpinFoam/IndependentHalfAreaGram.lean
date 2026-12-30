import LQG.SpinFoam.PointwiseMirrorFullTransfer

/- Actual independent half-link area coordinates with the six common
   seam lengths fixed. Four-dimensional Regge IFT and full Gram sewing
   are the analytic companion. -/
namespace LQG.SpinFoam.IndependentHalfAreaGram
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.PointwiseMirrorFullTransfer

def selR : List (Nat × Nat) :=
 [(1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(4,5),(4,13),(5,7),(8,9),(8,13),(9,11)]
def selS := selR.map permEdge

def jEntry (t : Nat × Nat × Nat) (e : Nat × Nat) : Int :=
  let a := length4200 t.1 t.2.1
  let b := length4200 t.2.1 t.2.2
  let c := length4200 t.1 t.2.2
  if e==(t.1,t.2.1) then b+c-a
  else if e==(t.2.1,t.2.2) then a+c-b
  else if e==(t.1,t.2.2) then a+b-c
  else 0

def matR : List (List Int) :=
 [[2,0,4,0,0,0,0,0,0,0,0,0],
 [6,0,0,0,9,0,0,0,0,0,0,0],
 [0,9,4,0,0,0,0,0,2,0,0,0],
 [0,10,0,0,0,5,0,0,0,0,0,0],
 [0,0,0,4,9,0,0,0,0,0,0,6],
 [0,0,0,1,0,5,0,0,0,0,0,0],
 [0,0,0,0,0,0,7,0,7,0,0,0],
 [0,0,0,0,0,0,2,2,0,0,0,0],
 [0,0,0,0,0,0,0,2,0,0,0,0],
 [0,0,0,0,0,0,0,0,0,7,0,7],
 [0,0,0,0,0,0,0,0,0,10,7,0],
 [0,0,0,0,0,0,0,0,0,0,7,0]]
def invR : List (List Int) :=
 [[10,6,1,9,5,2,6,1,10,2,3,8],
 [7,5,4,2,6,9,2,4,7,9,8,3],
 [9,8,5,1,3,10,8,5,6,10,4,7],
 [4,6,7,8,5,3,9,7,4,2,3,8],
 [8,1,3,5,4,6,7,3,8,6,9,2],
 [8,1,3,5,10,4,7,3,8,4,6,5],
 [0,0,0,0,0,0,0,6,5,0,0,0],
 [0,0,0,0,0,0,0,0,6,0,0,0],
 [0,0,0,0,0,0,8,5,6,0,0,0],
 [0,0,0,0,0,0,0,0,0,0,10,1],
 [0,0,0,0,0,0,0,0,0,0,0,8],
 [0,0,0,0,0,0,0,0,0,8,1,10]]
def matS : List (List Int) :=
 [[10,0,7,0,0,0,0,0,0,0,0,0],
 [2,0,0,0,2,0,0,0,0,0,0,0],
 [0,6,7,0,0,0,0,0,10,0,0,0],
 [0,10,0,0,0,5,0,0,0,0,0,0],
 [0,0,0,0,2,0,0,0,0,0,0,2],
 [0,0,0,1,0,5,0,0,0,0,0,0],
 [0,0,0,0,0,0,7,0,7,0,0,0],
 [0,0,0,0,0,0,6,9,0,0,0,0],
 [0,0,0,0,0,0,0,9,0,0,0,0],
 [0,0,0,0,0,0,0,0,0,7,0,7],
 [0,0,0,0,0,0,0,0,0,2,4,0],
 [0,0,0,0,0,0,0,0,0,0,4,0]]
def invS : List (List Int) :=
 [[0,6,0,0,5,0,0,0,0,8,5,6],
 [9,10,2,0,1,0,5,7,4,6,1,10],
 [8,4,0,0,7,0,0,0,0,9,7,4],
 [2,1,9,10,10,1,6,4,7,5,10,1],
 [0,0,0,0,6,0,0,0,0,3,6,5],
 [4,2,7,9,9,0,1,8,3,10,9,2],
 [0,0,0,0,0,0,0,2,9,0,0,0],
 [0,0,0,0,0,0,0,0,5,0,0,0],
 [0,0,0,0,0,0,8,9,2,0,0,0],
 [0,0,0,0,0,0,0,0,0,0,6,5],
 [0,0,0,0,0,0,0,0,0,0,0,3],
 [0,0,0,0,0,0,0,0,0,8,5,6]]

def ent (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0
def exactRows (fs : List (Nat × Nat × Nat)) (es : List (Nat × Nat))
    (M : List (List Int)) : Bool :=
  (List.range 12).all (fun i => (List.range 12).all (fun j =>
    jEntry (fs.getD i (0,0,0)) (es.getD j (0,0)) % 11==ent M i j))
def productEntry (N M : List (List Int)) (i j : Nat) : Int :=
  ((List.range 12).map (fun k => ent N i k * ent M k j)).sum % 11
def inverseCheck (N M : List (List Int)) : Bool :=
  (List.range 12).all (fun i => (List.range 12).all (fun j =>
      productEntry N M i j==(if i==j then 1 else 0)))

set_option maxHeartbeats 1000000 in
theorem selectedEdgesDisjoint :
    selR.length=12 ∧ selS.length=12 ∧
    selR.all (fun e => rEdges.contains e && !seamE.contains e)=true ∧
    selS.all (fun e => sEdges.contains e && !seamE.contains e)=true ∧
    selR.all (fun e => !selS.contains e)=true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem physicalLeftRows : exactRows rFaces selR matR=true := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem physicalRightRows : exactRows sFaces selS matS=true := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem physicalLeftRank : inverseCheck invR matR=true := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem physicalRightRank : inverseCheck invS matS=true := by decide +kernel

#print axioms selectedEdgesDisjoint
#print axioms physicalLeftRows
#print axioms physicalLeftRank
end LQG.SpinFoam.IndependentHalfAreaGram

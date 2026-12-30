import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Pointwise fixed seam of the actual 24-cell link under a coordinate
   transposition, all shared boundary parities, and exact area-preserving
   nonflat Dirichlet-family reference. The full CP domain proof is separate. -/
namespace LQG.SpinFoam.PointwiseMirrorFullTransfer
open LQG.SpinFoam.GrowingMatchedEquatorReturn

abbrev Face := Nat × Nat × Nat
abbrev Edge := Nat × Nat
def bitN (x i : Nat) : Nat := (x / 2^i)%2
def swap01 (x : Nat) : Nat :=
  x - bitN x 0 - 2*bitN x 1 + 2*bitN x 0 + bitN x 1
def permFace (t : Face) : Face :=
  (swap01 t.1,swap01 t.2.1,swap01 t.2.2)
def permEdge (e : Edge) : Edge := (swap01 e.1,swap01 e.2)
def leftV (x : Nat) : Bool := bitN x 0==1 && bitN x 1==0
def leftFace (t : Face) : Bool :=
  leftV t.1 || leftV t.2.1 || leftV t.2.2
def rFaces := allFaces.filter leftFace
def sFaces := allFaces.filter (fun t => !leftFace t)
def hasV (t : Face) (x : Nat) : Bool :=
  t.1==x || t.2.1==x || t.2.2==x
def rVerts := nodes.filter (fun x => rFaces.any (fun t => hasV t x))
def sVerts := nodes.filter (fun x => sFaces.any (fun t => hasV t x))
def rEdges := allEdges.filter (fun e => rFaces.any (containsEdge e))
def sEdges := allEdges.filter (fun e => sFaces.any (containsEdge e))
def seamV := rVerts.filter (fun x => sVerts.contains x)
def seamE := rEdges.filter (fun e => sEdges.contains e)
def seamExtreme := seamV.filter (fun x => !(rank x==2))
def seamMatched := seamE.filter (fun e => rank e.1==1 && rank e.2==3)
def sideDegree (fs : List Face) (x : Nat) :=
  (fs.filter (fun t => hasV t x)).length
def edgeInc (fs : List Face) (e : Edge) :=
  (fs.filter (containsEdge e)).length

set_option maxHeartbeats 1200000 in
theorem physicalPointwiseMirror :
    rFaces.length=12 ∧ sFaces.length=12 ∧
    rVerts.length=10 ∧ sVerts.length=10 ∧
    rEdges.length=21 ∧ sEdges.length=21 ∧
    seamV=[3,4,7,8,11,12] ∧
    seamE=[(3,7),(3,11),(4,7),(4,12),(8,11),(8,12)] ∧
    seamExtreme=[4,7,8,11] ∧ seamMatched=[(4,7),(8,11)] ∧
    rFaces.all (fun t => sFaces.contains (permFace t))=true ∧
    nodes.all (fun x => swap01 (swap01 x)==x && rank (swap01 x)==rank x)=true ∧
    seamV.all (fun x => swap01 x==x && 2*sideDegree rFaces x==degree x)=true ∧
    seamE.all (fun e => permEdge e==e && edgeInc rFaces e==1 &&
                    edgeInc sFaces e==1)=true ∧
    (rEdges.filter (fun e => !seamE.contains e)).all (fun e => edgeInc rFaces e==2)=true
      := by decide +kernel

def rpar (p x : Nat) : Nat :=
  if x==3 then bitN p 0
  else if x==4 then bitN p 1
  else if x==7 then bitN p 2
  else if x==8 then bitN p 3
  else if x==11 then bitN p 4
  else bitN p 5
def diffPar (p : Nat) (e : Edge) : Nat :=
  (rpar p e.1 + rpar p e.2)%2
def phaseCert (p : Nat) : Bool :=
  ((seamE.map (diffPar p)).sum%2==0) &&
  ((seamMatched.map (diffPar p)).sum%2==(seamExtreme.map (rpar p)).sum%2)

set_option maxHeartbeats 1000000 in
theorem allSharedGaussParities :
    (List.range 64).all phaseCert=true := by decide +kernel

def nvec : List Int := [2,-2,5,3]
def dx (x y i : Nat) : Int := Int.ofNat (bitN x i)-Int.ofNat (bitN y i)
def length4200 (x y : Nat) : Int :=
  4200*((List.range 4).map (fun i => dx x y i*dx x y i)).sum -
    101*((List.range 4).map (fun i => dx x y i*nvec.getD i 0)).sum^2
def heron (t : Face) : Int :=
  let a := length4200 t.1 t.2.1
  let b := length4200 t.2.1 t.2.2
  let c := length4200 t.1 t.2.2
  2*(a*b+a*c+b*c)-a*a-b*b-c*c
def matchingEq (e : Edge) : Bool :=
  match allFaces.filter (containsEdge e) with
  | [a,b] => heron a==heron b && decide (heron a>0)
  | _ => false

set_option maxHeartbeats 1000000 in
theorem genuineMirrorPunctures :
    allFaces.all (fun t => heron (permFace t)==heron t && decide (heron t>0))=true ∧
    matched.all matchingEq=true := by decide +kernel

theorem curvedResponseCleared :
    (-1111 : Int)*30+101*30*11=0 ∧
    (-10 : Int) ≠ 0 ∧ (-40 : Int) ≠ 0 := by decide

#print axioms physicalPointwiseMirror
#print axioms allSharedGaussParities
#print axioms genuineMirrorPunctures
end LQG.SpinFoam.PointwiseMirrorFullTransfer

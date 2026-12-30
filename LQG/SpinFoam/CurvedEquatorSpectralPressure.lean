import LQG.SpinFoam.CurvedCapSpectralTransport

/- Physical equatorial area rank at the actual reflected link. Combined
   with the established fourteen-cap-coordinate minor, this is the
   finite witness for full h-varying propagation tests. -/
namespace LQG.SpinFoam.CurvedEquatorSpectralPressure
open LQG.SpinFoam.CurvedCapSpectralTransport

def nodes : List Nat := (List.range 14).map (·+1)
def orderedEdge (x y : Nat) : Bool := decide (x<y) && (x &&& y == x)
def allEdges : List (Nat × Nat) :=
  nodes.flatMap (fun x => (nodes.filter (orderedEdge x)).map (fun y => (x,y)))
def allFaces : List (Nat × Nat × Nat) :=
  allEdges.flatMap (fun e => (nodes.filter (orderedEdge e.2)).map
    (fun z => (e.1,e.2,z)))

def compEdge (e : Nat × Nat) : Nat × Nat := (15-e.2,15-e.1)
def compFace (f : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (15-f.2.2,15-f.2.1,15-f.1)
def faces : List (Nat × Nat × Nat) := [(1,3,7),(1,3,11),(1,5,7),(1,5,13),(1,9,11),(1,9,13),(2,3,7),(2,3,11),(2,6,7),(2,10,11),(4,5,7),(4,6,7)]
def selected : List (Nat × Nat) := [(1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(2,3),(2,6),(2,7),(2,10),(4,5),(4,7)]

def sideEdges (f : Nat × Nat × Nat) : List (Nat × Nat) :=
  [(f.1,f.2.1),(f.1,f.2.2),(f.2.1,f.2.2)]
def edgeLength (e : Nat × Nat) : Int := length3900 e.1 e.2

def eqJac (i j : Nat) : Int :=
  let sides := sideEdges (faces.getD i (0,0,0))
  let total := (sides.map edgeLength).sum
  let e0 := selected.getD j (0,0)
  (sides.map (fun e =>
    if e=e0 ∨ e=compEdge e0 then total-2*edgeLength e else 0)).sum

def inverse7 : List (List Int) := [
  [0,6,0,0,1,0,0,0,0,0,0,0],
  [2,3,5,0,4,0,0,0,0,0,0,0],
  [1,5,0,0,2,0,0,0,0,0,0,0],
  [3,1,4,6,6,1,6,2,1,2,1,6],
  [0,0,0,0,2,0,0,0,0,0,0,0],
  [5,4,2,3,3,0,0,0,0,1,4,3],
  [0,0,0,0,0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,3,1,4,0,0,0],
  [0,0,0,0,0,0,2,3,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,2,1,6],
  [0,0,0,0,0,0,0,0,0,0,3,4],
  [0,0,0,0,0,0,0,0,0,0,0,6]
]

def eqInvProduct (i j : Nat) : Int :=
  ((List.range 12).map (fun k =>
    (inverse7.getD i []).getD k 0 * eqJac k j)).sum % 7

theorem reflectedLinkIncidence :
    allEdges.length=36 ∧ allFaces.length=24 ∧ faces.length=12 ∧ selected.length=12 ∧
    faces.all (fun t => allFaces.contains t && !(faces.contains (compFace t)))=true ∧
    allFaces.all (fun t => faces.contains t || faces.contains (compFace t))=true ∧
    selected.all (fun e => allEdges.contains e && !(selected.contains (compEdge e)))=true :=
  by decide +kernel

set_option maxHeartbeats 1000000 in
theorem equatorPhysicalRankWitness :
  ((List.range 12).all (fun i => (List.range 12).all (fun j =>
    eqInvProduct i j == (if i=j then 1 else 0))))=true := by decide +kernel

/-- A good equatorial window has mean response at least a/2 and
    weak-channel contribution at most a/4. Clear the common
    positive normalization to obtain the rank budget. -/
theorem oneWindowRank (M R a scale : Int)
    (h : 2*M*a ≤ 4*scale*R+M*a) :
    M*a ≤ 4*scale*R := by
  have hh : 2*(M*a) ≤ 4*scale*R+M*a := by simpa [Int.mul_assoc] using h
  omega

#print axioms reflectedLinkIncidence
#print axioms equatorPhysicalRankWitness
end LQG.SpinFoam.CurvedEquatorSpectralPressure

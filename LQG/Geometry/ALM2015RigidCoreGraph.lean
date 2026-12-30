/- Explicit simple asymmetric 4-regular core for the original ALM
   finite-loop vacuum solution. Color refinement from triangle counts
   separates every vertex; relabel invariance of signatures in note. -/
namespace LQG.Geometry.ALM2015RigidCoreGraph

def adj : Array (List Nat) :=
  #[[2,4,5,8], [2,3,6,9], [0,1,3,9], [1,2,7,8], [0,6,7,8],
    [0,6,8,9], [1,4,5,7], [3,4,6,9], [0,3,4,5], [1,2,5,7]]

def neighbors (v : Nat) : List Nat := adj[v]!

def validGraph : Bool := (List.range 10).all fun i =>
    (neighbors i).length == 4 &&
    !(neighbors i).contains i &&
    (neighbors i).all (fun j => j < 10 && (neighbors j).contains i)

theorem genuineFourRegular : validGraph = true := by decide

def triangles (v : Nat) : Nat :=
  (neighbors v).foldl (fun a i => a+
    ((neighbors v).filter (fun j => i < j && (neighbors i).contains j)).length) 0

def initialColors : Array Nat := ((List.range 10).map triangles).toArray

/-- Base five encodes multiplicities 0..4 uniquely.  No edge/vertex
    ordering is used by the signature beyond the old color. -/
def signature (colors : Array Nat) (i : Nat) : Nat × Nat :=
    (colors[i]!, (neighbors i).foldl (fun a j => a+5^colors[j]!) 0)

def lessSig (x y : Nat × Nat) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

def refine (colors : Array Nat) : Array Nat :=
  ((List.range 10).map fun i =>
     ((List.range 10).filter
       (fun j => lessSig (signature colors j) (signature colors i))).length).toArray

def finalColors : Array Nat := refine (refine (refine initialColors))

theorem triangleColors :
    initialColors = #[2,2,2,1,2,1,1,1,2,1] := by decide

theorem verticesSeparated : finalColors.toList.Nodup := by decide

#print axioms genuineFourRegular
#print axioms triangleColors
#print axioms verticesSeparated
end LQG.Geometry.ALM2015RigidCoreGraph

import Lean
namespace LQG.SpinFoam.HexWilsonFillings
abbrev Tri := Nat × Nat × Nat
abbrev Tet := Nat × Nat × Nat × Nat
def seed : List Tet := [(0,1,2,3),(1,2,3,4),(2,3,4,5)]
def faces : Tet → List Tri
 | (a,b,c,d) => [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]
def allFaces := seed.flatMap faces
def bd := allFaces.filter (fun t => allFaces.count t == 1)
def red (v : Nat) : Nat := if v<3 then 1 else 0
def rt : Tri → Nat | (a,b,c) => red a + red b + red c
def rq : Tet → Nat | (a,b,c,d) => red a + red b + red c + red d
def hexagon : List Tri := [(0,1,3),(0,2,3),(2,3,5),(2,4,5),(1,2,4),(1,3,4)]
def verts : Tri → List Nat | (a,b,c) => [a,b,c]
def seam (x y : Tri) : Bool :=
  let s := (verts x).filter (fun v => (verts y).contains v)
  s.length == 2 && (s.map red).sum == 1
theorem boundaryColors : (List.range 4).map (fun j => (bd.map rt).count j) = [1,3,3,1] := by decide
theorem interiorColors : seed.map rq = [3,2,1] := by decide
theorem closedHex : (hexagon.zip (hexagon.drop 1 ++ hexagon.take 1)).all (fun p => seam p.1 p.2) = true := by decide
theorem allMixedOnBoundary : hexagon.all (fun t => bd.contains t) = true := by decide
theorem exteriorPower (k : Int) : 2*(3+k)-(2*k+1)=5 := by omega
#print axioms boundaryColors
#print axioms closedHex
end LQG.SpinFoam.HexWilsonFillings

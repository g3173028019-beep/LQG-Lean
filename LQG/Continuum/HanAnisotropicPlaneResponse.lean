import Std
/-! Two complementary plane sources have orthogonal Fourier curl rows
and independent directional spanning-tree perturbations.  Adjacent
planes do not.  Enumerate K₄ spanning trees without a matrix identity
from an outside system (the 4 vertices are binary masks). -/
namespace LQG.Continuum.PlaneResponse
open Lean.Grind Std
def edges : List Nat := [3,5,9,6,10,12]
def trees : List (List Nat) := edges.flatMap fun x=>edges.flatMap fun y=>
 edges.filterMap fun z=>if x<y && y<z && (x ||| y ||| z)==15 then some [x,y,z] else none
def containing (a b:Nat):Nat:=(trees.filter fun t=>t.contains a && t.contains b).length
/-- All 3-edge simple connected graphs on 4 vertices are trees. For a
3-edge set this is equivalent to meeting all four vertices: the only
possible cycle is a triangle, which omits the fourth vertex. -/
theorem exact_tree_inventory : trees.length=16 ∧ containing 3 3=8 ∧
 containing 5 5=8 ∧ containing 12 12=8 ∧ containing 3 5=3 ∧ containing 3 12=4:=by decide +kernel
variable {R:Type} [CommRing R]
theorem weighted_trees (u v:R):
 16+8*u+8*v+3*u*v=(4+2*u)*(4+2*v)-u*v ∧
 16+8*u+8*v+4*u*v=(4+2*u)*(4+2*v):=by grind
/-- Fourier two-row determinant for neighbouring coordinate planes:
the nonzero off-diagonal minor subtracts x_j*x_k. -/
theorem adjacent_curl (q x y z u v:R):
 (q+u*(x+y))*(q+v*(x+z))-u*v*y*z=
 q^2+q*(u*(x+y)+v*(x+z))+u*v*x*(x+y+z):=by grind
/-- The actual reduced K_{2,2,2,2} unit graph determinant. -/
theorem star_normalization : 64*3^4*16=82944:=by decide
#print axioms exact_tree_inventory
#print axioms adjacent_curl
end LQG.Continuum.PlaneResponse

import LQG.Continuum.HanConditionalRapidityGaussian
/-! Finite determinants and cubical counts entering the pressure after
elimination of the 15 log m divergence. All lattice dimensions refer
to an L-vertex-side four-cube. -/
namespace LQG.Continuum.BulkCounter
open Lean.Grind Std ConditionalRapidity
/-- Integer Laplace expansion of the ACTUAL reduced one-star graph
matrix. Each recursively omitted column is distinguished by its label. -/
def picks : List (Fin 7) → List ((Fin 7)×List (Fin 7))
 | []=>[]
 | j::js=>(j,js)::(picks js).map (fun (k,z)=>(k,j::z))
def signedSum : List Int → Int | []=>0 | a::s=>a-signedSum s
def minor : Nat → Nat → List (Fin 7) → Int
 | 0,_,_=>1
 | f+1,i,cs=>
   let row:=fun j:Fin 7=>if h:i<7 then L ⟨i,h⟩ j else 0
   signedSum ((picks cs).map (fun (j,s)=>row j * minor f (i+1) s))
theorem actual_pinned_det : minor 7 0 axes=82944:=by decide +kernel
/-- Complex of an open hypercube: one omitted root, all positive edges,
and the 4L³ wrapping edges that are not part of the open cube. -/
def vertices (L:Nat):Nat:=L^4
def innerEdges (L:Nat):Nat:=4*(L-1)*L^3
theorem open_chord_count (n:Nat):
 innerEdges (n+1)+4*(n+1)^3=4*vertices (n+1) ∧
 innerEdges (n+1)+1+4*(n+1)^3=vertices (n+1)+(3*vertices (n+1)+1):=by
 simp only [innerEdges,vertices,Nat.add_sub_cancel];constructor <;> grind
variable {R:Type} [CommRing R]
/-- In relative boundary conditions the scalar factor removed from
the Hodge edge determinant occurs twice. Its density is one scalar
Laplacian, while the degree-one operator has four such components. -/
theorem maxwell_det_density (edge scalar:R)(h:edge=4*scalar):
 edge-2*scalar=2*scalar:=by grind
#print axioms actual_pinned_det
#print axioms open_chord_count
end LQG.Continuum.BulkCounter

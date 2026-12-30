/- Genuine spin-2 special-loop area response: exact trace constants in
   one non-normalized weight basis of the actual spin-2 representation.
   No assertion here about dust-clock domains or surface observability. -/
namespace LQG.Geometry.QSDVertexAreaPolarization
open Lean.Grind
abbrev M := Fin 5 → Fin 5 → Int
def sum5 (f:Fin 5 → Int):Int:=f 0+f 1+f 2+f 3+f 4
def mul (A B:M):M:=fun i j=>sum5 fun t=>A i t*B t j
def tr (A:M):Int:=sum5 fun i=>A i i
-- Use weight m=j-2 for j=0,...,4 and the standard sl2 action on
-- monomials (nonorthonormal basis, but the trace is basis-independent).
def Z:M:=fun i j=>if i=j then (Int.ofNat i.val)-2 else 0
def X2:M:=fun i j=>
 if i.val=j.val+1 then 4-(Int.ofNat j.val)
 else if j.val=i.val+1 then Int.ofNat j.val else 0
def XSq:=mul X2 X2
def ZSq:=mul Z Z
theorem actual_spin2_quartic_traces :
 tr (mul ZSq XSq)=52 ∧ tr (mul (mul Z X2) (mul Z X2))=32 ∧
 tr (mul Z X2)=0 ∧ tr ZSq=10 := by decide +kernel
-- For physical orthonormal generators these give normalized traces 13/5
-- and 8/5, and the fixed face dot is -1/9. The endpoint sign reverses
-- the cross trace, hence Gram with common positive factor [[117,8],[8,117]]/45.
theorem actual_face_pair :
 (2:Int)*2+2*(-2)+1*(-1)=(-1) ∧
 52*45=13*20*9 ∧ 32*45=8*20*9 ∧
 117*117-8*8=13625 ∧ 117-8=109 ∧ 117+8=125 := by decide +kernel

variable {R:Type} [CommRing R]
theorem gram_diagonalization (x y:R):
 2*(117*x*x+16*x*y+117*y*y)=125*(x+y)*(x+y)+109*(x-y)*(x-y) := by grind
theorem gram_inverse (x y:R):
 117*(117*x-8*y)+8*(117*y-8*x)=13625*x ∧
 8*(117*x-8*y)+117*(117*y-8*x)=13625*y := by grind
-- Once the scalar volume channel is nonzero, the two-area plus volume
-- coefficient matrix has a nonzero cleared determinant, independent of
-- the other polarizations' volume coefficients. Check elimination.
theorem three_readout_elimination (x y z u v w:R):
  u*(117*x-8*y)+v*(117*y-8*x)
  +(13625*z-u*(117*x-8*y)-v*(117*y-8*x))*w
  =13625*z*w+(1-w)*(u*(117*x-8*y)+v*(117*y-8*x)) := by grind
#print axioms actual_spin2_quartic_traces
#print axioms actual_face_pair
#print axioms gram_diagonalization
#print axioms gram_inverse
#print axioms three_readout_elimination
end LQG.Geometry.QSDVertexAreaPolarization

/- The full six genuine regular-tetra old wedges and their three
   complementary commuting pairs, and exact row Gram constants for
   the joint sharp area-difference velocity obstruction. -/
namespace LQG.Geometry.QSDDustJointAreaVelocityGap
open Lean.Grind
abbrev W := Fin 4 × Fin 4
def g0 : List W := [(0,1),(2,3)]
def g1 : List W := [(0,2),(1,3)]
def g2 : List W := [(0,3),(1,2)]
def meet (w z:W):Bool:=w.1==z.1 || w.1==z.2 || w.2==z.1 || w.2==z.2
def crossMeet (a b:List W):Bool:=a.all fun i=>b.all fun j=>meet i j
def allW := g0++g1++g2
def incidence (i:Fin 4) (w:W):Bool:=i==w.1 || i==w.2
theorem true_full_wedge_groups :
 allW.length=6 ∧
 (([0,1,2,3]:List (Fin 4)).all fun i=>(allW.filter (incidence i)).length==3)=true ∧
 crossMeet g0 g1=true ∧ crossMeet g0 g2=true ∧ crossMeet g1 g2=true ∧
 meet (0,1) (2,3)=false ∧ meet (0,2) (1,3)=false ∧ meet (0,3) (1,2)=false := by decide +kernel
variable {R:Type} [CommRing R]
-- Full vertex-row Gram diagonal 3p and offdiagonal r, exact
-- on the sum-zero area-difference subspace. Bilinear form so it also
-- applies to a Hermitian pairing by substituting conjugate x.
theorem vertex_row_gram (p r x0 x1 x2 x3 y0 y1 y2 y3:R):
 x0*(3*p*y0+r*(y1+y2+y3))+
 x1*(3*p*y1+r*(y0+y2+y3))+
 x2*(3*p*y2+r*(y0+y1+y3))+
 x3*(3*p*y3+r*(y0+y1+y2)) =
 (3*p-r)*(x0*y0+x1*y1+x2*y2+x3*y3) +
 r*(x0+x1+x2+x3)*(y0+y1+y2+y3) := by grind
-- Cleared actual spin2 endpoint coefficients p=39/15,r=8/15.
-- raising minus removed sum mode =280/15; adjoint row bound=218/15.
theorem actual_positive_joint_gap :
 (12:Int)*39-4*(39+8)=280 ∧
 2*(3*39-8)=218 ∧ 280-218=62 ∧ 280>218 ∧
 62*62*4200=961*(4*280*15) := by decide +kernel
#print axioms true_full_wedge_groups
#print axioms vertex_row_gram
#print axioms actual_positive_joint_gap
end LQG.Geometry.QSDDustJointAreaVelocityGap

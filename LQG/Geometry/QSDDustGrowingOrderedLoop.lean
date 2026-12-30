/- Actual ordered-wedge partition for the growing-tower area-difference
   velocity, and cleared free-product resolvent consistency relation.
   Spectral limits are analytic, not claimed in this finite leaf. -/
namespace LQG.Geometry.QSDDustGrowingOrderedLoop
open Lean.Grind
abbrev W := Fin 4 × Fin 4
def g0 : List W := [(0,1)]
def g1 : List W := [(0,2),(1,3)]
def g2 : List W := [(0,3),(1,2)]
def meet (w z:W):Bool:=w.1==z.1 || w.1==z.2 || w.2==z.1 || w.2==z.2
def crossMeet (a b:List W):Bool:=a.all fun i=>b.all fun j=>meet i j
-- Actual five active wedges partition into a half-line and two
-- disjoint-wedge commuting grids, with every cross-group pair dependent.
theorem actual_free_product_partition :
 (g0++g1++g2).length=5 ∧
 crossMeet g0 g1=true ∧ crossMeet g0 g2=true ∧ crossMeet g1 g2=true ∧
 meet (0,2) (1,3)=false ∧ meet (0,3) (1,2)=false := by decide +kernel

variable {R:Type} [CommRing R]
-- At imaginary z=i*eta the common root resolvent coefficient satisfies
-- m(eta+a+b+c)=1, y_i=eta+sum_{j ≠ i}a_j, so sum y_i*m=2+eta*m.
theorem actual_three_branch_cleared_relation (eta a b c m:R)
 (h:m*(eta+a+b+c)=1) :
 (eta+b+c)*m+(eta+a+c)*m+(eta+a+b)*m=2+eta*m := by
 grind
-- The putative three large-imaginary branch limits each yield one;
-- the exact root relation instead gives two when eta*m→0.
theorem incompatible_limit_constants : (1:Int)+1+1=3 ∧ 3≠2 := by decide +kernel
#print axioms actual_free_product_partition
#print axioms actual_three_branch_cleared_relation
#print axioms incompatible_limit_constants
end LQG.Geometry.QSDDustGrowingOrderedLoop

import Std
namespace LQG.Geometry.SingleFaceWilsonMixing
open Lean.Grind
variable {R : Type} [CommRing R]
/-- The CG one-row ratio is centered at k^2=nM, not k=M.  This is the
center giving the correct dihedral/grasp symbol for the completed Gauss state. -/
theorem crossing (n m k:R):
 (k+m)*(n-k)-(k-m)*(n+k)=2*(n*m-k^2) := by grind
/-- Scaled coordinate p and regular metric: the class transfer and the
signed volume need not approach the same law. -/
theorem regular_shape (p r:R) (hp:3*p^2=1) (hr:r^2=1-p^2):
 3*(2*p^2-1) = -1 ∧ 27*(2*p*r^2)^2=16 := by
 constructor
 · grind
 · calc 27*(2*p*r^2)^2=4*(3*p^2)*(3-3*p^2)^2 := by rw [hr];grind
        _=16 := by rw [hp];grind
/-- Actual r-conditioned finite Clebsch row, reduced to extremal
factors. Small rational row as an exact independent normalization check. -/
def fact : Nat→Nat | 0=>1 | n+1=>(n+1)*fact n
def coeff (n r k:Nat):Rat:=
 if n-r≤k ∧ k≤n then
 ((2*k+1)*fact n*fact r*fact (k+(n-r)):Nat)/
 ((fact (n+k+1)*fact (n-k)*fact (n-r)*fact (k-(n-r)):Nat):Rat)
 else 0
theorem interior_row : (coeff 4 2 2,coeff 4 2 3,coeff 4 2 4)=(2/7,1/2,3/14) := by decide +kernel
#print axioms crossing
#print axioms regular_shape
#print axioms interior_row
end LQG.Geometry.SingleFaceWilsonMixing

import Std
namespace LQG.Geometry.DipoleMetricSwap
open Lean.Grind
variable {R:Type} [CommRing R]
structure Pair (R:Type) where
 f:R
 k:R
def lap (n:R) (v:Pair R):Pair R:=⟨2*n*v.f+2*v.k,2*v.f+2*n*v.k⟩
theorem eigen_channels (n:R) (v:Pair R):
 (lap n v).f+(lap n v).k=(2*n+2)*(v.f+v.k) ∧
 (lap n v).f-(lap n v).k=(2*n-2)*(v.f-v.k) := by
 dsimp [lap];constructor <;> grind
/-- For two disjoint differences of face occupations, the uncanceled part
of the U(N) Casimir cross term is twice the (ordered-symmetrized) exchange. -/
theorem cancel_single_indices (t u v w x y z s:R):
 (2*t*u-x-z)-(2*t*v-y-z)-(2*w*u-x-s)+(2*w*v-y-s)
 =2*(t-w)*(u-v) := by grind
/-- Actual pair-of-face quadratic readout recovered from the symmetric
Schwinger transfers, after twice taking a difference of boundary colors. -/
theorem pair_shape (n1 n2 n3 n4 g13 g14 g23 g24:R):
 (4*g13+n1*n3+n1+n3)-(4*g14+n1*n4+n1+n4)
 -(4*g23+n2*n3+n2+n3)+(4*g24+n2*n4+n2+n4)
 =4*(g13-g14-g23+g24)+(n1-n2)*(n3-n4) := by grind

/-- Coupling a rank-one vector to the pair spin changes k by at most one.
Exchange antisymmetry rules out the diagonal, yielding precisely adjacent
measured color channels on the two nodes. -/
theorem neighbor (k l:Nat) (hu:k≤l+1) (hd:l≤k+1) (hn:k≠l):
 k+1=l ∨ l+1=k := by omega
#print axioms eigen_channels
#print axioms pair_shape
end LQG.Geometry.DipoleMetricSwap

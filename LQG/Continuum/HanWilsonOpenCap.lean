import Std
/-! A physical reflection cut at two LINK midpoints: gluing cap depths
i,j gives i+j+1 edges; two independent variable widths in one true
Gram matrix control extrapolation from a finite central square. -/
namespace LQG.Continuum.WilsonCap
open Lean.Grind Std
def span (i j:Nat):Nat:=i+j+1
theorem odd_diagonal (i:Nat):span i i=2*i+1:=by simp [span];omega
theorem determinant_widths (n:Nat):
 span n (n+2)=2*(n+1)+1 ∧ span n n=2*n+1 ∧
 span (n+2) (n+2)=2*(n+2)+1:=by simp [span];omega
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]
/-- Convex extrapolation written without division. Here the factor
b-n is NONpositive; the base cap takes an upper, not a lower. -/
theorem seed_to_strip {b n s w c e:R} (b0:0≤b)(nb:b≤n)
 (n0:0≤n)(seed: -c*b≤s)(base:w≤e)
 (bs:R)(step:n*s+(b-n)*w≤bs):
 -n*(c*b+e)+b*e≤bs:=by
 have f:=OrderedRing.mul_le_mul_of_nonneg_left seed n0
 have d:0≤n-b:=by grind
 have h:=OrderedRing.mul_le_mul_of_nonneg_left base d
 grind
#print axioms determinant_widths
#print axioms seed_to_strip
end LQG.Continuum.WilsonCap

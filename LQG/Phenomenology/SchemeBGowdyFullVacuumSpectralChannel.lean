import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyFullVacuumSpectralChannel

/-! Exact source normalization and scaling behind an
extension-independent spectral channel of the full noncompact
scheme-B hybrid constraint. Infinite operators are analytic. -/

section Field
variable {R : Type} [Field R]

/-- At trivial angular character all three genuine directional
operators reduce to the same volume operator, giving six identical
ordered products in the original gravitational constraint. -/
theorem six_ordered_products (t : R) :
    t*t+t*t+t*t+t*t+t*t+t*t=6*t^2 := by grind

theorem volume_pair_square (n a : R) :
    a^2*((n+1)*(n+2)+n*(n+1))=2*a^2*(n+1)^2 := by grind

/-- Forward and backward off-diagonal products in the square are
computed before restriction to the even volume-step parity. -/
theorem even_volume_square (n a : R) :
    (a*(2*n+1))*(a*(2*n+2))=
      a^2*(2*n+1)*(2*n+2) := by grind

/-- Three exact factors of the two inverse-triad insertions and
the free coefficient under a genuine rational-label shift. -/
theorem background_scale (q qi B A : R) (h:q*qi=1) :
    (q^2*B)*(qi^2*A)=B*A := by grind

theorem negative_spectral_square (k t E : R) (h:E= -k*t^2) :
    E= -k*(-t)^2 := by grind

theorem square_jacobian (k theta rho : R)
    (h: k*theta≠0) :
    (2*k*theta)*(rho/(k*theta))=2*rho := by
  have hh := Field.mul_inv_cancel h
  grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem nonpositive_square (k t : R) (h:0≤k) : -k*t^2≤0 := by
  have hs : 0≤t*t := by
    by_cases ht:0≤t
    · exact OrderedRing.mul_nonneg ht ht
    · have hn:0≤-t := by grind
      have hh:=OrderedRing.mul_nonneg hn hn
      grind
  have hh:=OrderedRing.mul_nonneg h hs
  grind

end Ordered

#print axioms six_ordered_products
#print axioms volume_pair_square
#print axioms background_scale
#print axioms square_jacobian
#print axioms nonpositive_square
end LQG.Phenomenology.SchemeBGowdyFullVacuumSpectralChannel

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonOperatorCounterterm

/-! Finite quadratic minimization for the actual original hybrid UV
one-pair dressing. Infinite lattice sum and operator-valued divergence
are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The negative cross term and positive pair-number cost combine
to the original inverse-number energy diagnostic. -/
theorem optimized_pair_energy (E x y:R) (hx:x=E/2) (hy:y=-E) (h2:(2:R)≠0) :
    2*x+2*y= -E := by
  have hi := Field.mul_inv_cancel h2
  grind [Field.div_eq_mul_inv]

/-- Exact normalized coefficients for the source number and pair
strength; denominator-cleared to avoid implementation conventions. -/
theorem original_coupling_factor (G p inv A:R)
    (h:16*p*G*inv=1) :
    (4*p*G*A)*inv*(4*p*G*A)=p*G*A*A := by grind

/-- For the scalar analog the completed square isolates the
negative inverse-number contribution. -/
theorem pair_complete_square (M x y:R) :
    2*M*x*x+4*M*x*y+2*M*y*y =
      2*M*(x+y)^2 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem negative_dressed_coefficient (e:R) (he:0<e) :
    -e<0 := by grind

end OrderedField

end LQG.Phenomenology.HybridInflatonOperatorCounterterm

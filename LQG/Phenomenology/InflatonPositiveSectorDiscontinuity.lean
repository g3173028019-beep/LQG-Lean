import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonPositiveSectorDiscontinuity

/-! Original massive-clock slice: exact parameter midpoint sign
test and finite-difference remainder normalizations. Spectral-sector
and Cauchy-propagator obstructions are analytical. -/

section Field
variable {R : Type} [Field R]

theorem intermediate_dispersion (g h k:R) (hk:2*k=g+h) :
    2*(k-g)=h-g ∧ 2*(k-h)=g-h := by
  constructor <;> grind

theorem growing_mode_residual (T g g0 n u:R) :
    T-g*n*n*u+g0*n*n*u=
      T+(g0-g)*n*n*u := by grind

theorem relative_support_error (n m:R) :
    n*n-m*m=(n-m)*(n+m) := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem opposite_spectral_signs (g h k:R)
    (hh:g<h) (hk:2*k=g+h) :
    0<k-g ∧ k-h<0 := by
  constructor <;> grind

end OrderedField

end LQG.Phenomenology.InflatonPositiveSectorDiscontinuity

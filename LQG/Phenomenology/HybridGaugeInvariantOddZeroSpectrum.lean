import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantOddZeroSpectrum

/-! Exact polynomial spectral remainder certificates used on the
true high alternating Λ/J lattice. These are global in the actual
nonnegative geometry spectral variable t², not finite-matrix
eigenvalues. The original Weyl construction is analytic. -/
section Ring
variable {R : Type} [CommRing R]

/-- 128 times the Taylor inverse-square-root polynomial, evaluated
on t², has a global fifth-order remainder at t=1. -/
theorem inverse_root_remainder (t : R) :
    t*(128-64*(t^2-1)+48*(t^2-1)^2-40*(t^2-1)^3+
      35*(t^2-1)^4)-128 =
    (t-1)^5*(35*t^4+175*t^3+345*t^2+325*t+128) := by grind

/-- 16 times the cubic Taylor square-root polynomial. -/
theorem root_remainder (t : R) :
    16*t-(16+8*(t^2-1)-2*(t^2-1)^2+(t^2-1)^3) =
    -(t-1)^4*(t^2+4*t+5) := by grind

theorem actual_two_row_det (diagA diagB link : R) :
    diagA*diagB-link*link=diagA*diagB-link^2 := by grind

end Ring

#print axioms inverse_root_remainder
#print axioms root_remainder
end LQG.Phenomenology.HybridGaugeInvariantOddZeroSpectrum

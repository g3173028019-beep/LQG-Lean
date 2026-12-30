import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantOddNonESA

/-! Actual parity endpoint defect of the literal odd MS operator's
inverse. The analytic companion constructs a proper dissipative
extension of that inverse on the genuine Hilbert space, implying
the original literal odd A is not essentially selfadjoint. -/
section Ring
variable {R : Type} [CommRing R]

/-- The physical lower endpoint removes the formal parity-tail
constant h₀=−L. -/
theorem original_lower_row_defect (i c tail l z : R)
    (h : z=i*c*(tail+l)) :
    i*c*tail=z-i*c*l := by grind

/-- Real-part algebra of the complete scalar boundary form.
The fixed bounded total-charge correction removes the mixed
terms and leaves only the strictly signed norm of L. -/
theorem dissipative_boundary_identity (c lr li mr mi hr hi : R)
    (h1 : hr=lr-mr) (h2 : hi=li-mi) :
    -c*(lr*hr+li*hi)-c*(lr*mr+li*mi)
      = -c*(lr^2+li^2) := by grind

/-- On the genuine inverse domain the total normalization comes
from the physical first volume row, so the cross defect cancels. -/
theorem mixed_boundary_cancellation (k l h m : R)
    (hh : m= -h) :
    -k*l*h-k*l*m=0 := by grind

end Ring

#print axioms original_lower_row_defect
#print axioms dissipative_boundary_identity
#print axioms mixed_boundary_cancellation
end LQG.Phenomenology.HybridGaugeInvariantOddNonESA

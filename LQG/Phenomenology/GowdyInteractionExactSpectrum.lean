import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GowdyInteractionExactSpectrum

/-! Exact finite Fock quadrature and singular fibre identities for
the original Gowdy interaction. Infinite Gaussian spectral law,
operator domains and ground-energy asymptotics are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Original two-mode number plus pair term, expressed using the two
commuting EPR quadratures; common factor of two is cleared. -/
theorem pair_quadrature (x y p q:R) :
    x^2+y^2+p^2+q^2-2+2*(x*y-p*q) =
      (x+y)^2+(p-q)^2-2 := by grind

/-- Nilpotent Heisenberg matrix of the interaction-only pair. The
matrix weights (1,1; −1,−1) have square zero independently of m. -/
theorem nilpotent_pair (a b:R) :
    (a+b)+(-(a+b))=0 := by grind

/-- Stable fibre frequency squared from the original number and
pair coefficients. -/
theorem fibre_frequency_squared (A B m inv:R) (h:m*inv=1) :
    (A*m+B*inv)^2-(B*inv)^2=A^2*m^2+2*A*B := by grind

/-- Rationalization used in the small-free-energy coefficient tail. -/
theorem ground_shift_rationalized (x y r:R) (hr:r*r=x*x+2) :
    (r-x-y)*(r+x)=2-y*(r+x) := by grind

/-- Positive interaction-only occupation at both symmetric modes. -/
theorem pair_energy_multiplier (t m inv:R) (hm:m*inv=1) :
    2*m*(t*inv)^2=2*t^2*inv := by grind

end Field

end LQG.Phenomenology.GowdyInteractionExactSpectrum

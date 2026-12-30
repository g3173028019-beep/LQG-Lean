import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GowdySchemeARealityNormComparison

/-! Exact scalar part of the coarea half-density comparison.
The analytical companion proves the genuinely operator-valued
infinite-rank trace obstruction to bare initial normalization. -/
section Field
variable {R : Type} [Field R] [IsCharP R 0]

/-- Actual D²/(2γ²) derivative and its inverse Jacobian cancel
when switching the spectral matrix density to Lebesgue D. -/
theorem coarea_density_cancellation (d gamma2 pi rho : R)
    (hd:d≠0) (hg:gamma2≠0) :
    (pi*gamma2/d)*rho*(d/gamma2)=pi*rho := by grind

/-- A scalar rescaling could repair two positive eigenvalue
norms only if the two actual eigenvalues already agree. -/
theorem one_scalar_two_weights (c r1 r2 : R)
    (h1:c^2*r1=1) (h2:c^2*r2=1) :
    r1=r2 := by grind

end Field

#print axioms coarea_density_cancellation
#print axioms one_scalar_two_weights
end LQG.Phenomenology.GowdySchemeARealityNormComparison

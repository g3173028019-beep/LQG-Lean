/- Actual finite scaled-clock graph branching with stationary leading
   metric. Kernel checks the finite norm/probability algebra; true
   norm convergence and spectral readouts are analytic. -/
namespace LQG.Geometry.QSDMasterALMScaledMetricStationarity
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Two equal contributions to a perturbation bound have the
    indicated common squared constant factor after clearing. -/
theorem triangleSquareCleared (a b : R) :
 2*(a*a+b*b)-(a+b)*(a+b)=(a-b)*(a-b) := by grind

/-- The normalized first-loop amplitude has leading quadratic
    probability, here its real/imaginary parts. -/
theorem amplitudeTimeSquare (t a b : R) :
 (t*a)*(t*a)+(t*b)*(t*b)=t*t*(a*a+b*b) := by grind

#print axioms triangleSquareCleared
#print axioms amplitudeTimeSquare
end LQG.Geometry.QSDMasterALMScaledMetricStationarity

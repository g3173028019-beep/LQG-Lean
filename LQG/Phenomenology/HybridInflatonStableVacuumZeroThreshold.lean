import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonStableVacuumZeroThreshold

/-! Exact original oscillator vacuum shift rationalization and
fixed finite low-subtraction difference. The genuine continuum
prepared threshold spectral calculation is analytical. -/

section Field
variable {R : Type} [Field R]

theorem stable_rational_shift
    (w wi xi om e : R)
    (hw:w*wi=1)
    (ho:om^2=w^2-4*xi^2*wi^2)
    (he:2*e=om-w+2*xi^2*wi^3) :
    2*e*(om+w)^2= -8*xi^4*wi^5 := by grind

theorem uncorrected_quadratic_shift
    (eFull eHigh xi lowCoeff : R)
    (h:eHigh=eFull-xi^2*lowCoeff) :
    eFull-eHigh=xi^2*lowCoeff := by grind

theorem stable_ground_square_balance
    (w wi xi om : R)
    (hw:w*wi=1)
    (ho:om^2=w^2-4*xi^2*wi^2) :
    (w-om)*(w+om)=4*xi^2*wi^2 := by grind

theorem quartic_scale (C x scale eps z : R)
    (hx:x=scale*z) (he:C*scale^4=eps) :
    C*x^4=eps*z^4 := by grind

theorem square_scale (C x scale eps z : R)
    (hx:x=scale*z) (he:C*scale^2=eps) :
    C*x^2=eps*z^2 := by grind

theorem additive_finite_subtraction (e1 e2 full xi c1 c2 : R)
    (h1:e1=full-xi^2*c1) (h2:e2=full-xi^2*c2) :
    e1-e2=xi^2*(c2-c1) := by grind

end Field

#print axioms stable_rational_shift
#print axioms uncorrected_quadratic_shift
#print axioms quartic_scale
end LQG.Phenomenology.HybridInflatonStableVacuumZeroThreshold

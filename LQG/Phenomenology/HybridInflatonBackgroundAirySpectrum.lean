import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonBackgroundAirySpectrum

/-! Actual background a high-volume/high-massive-oscillator
synchronized Airy preparation. The source graph and spectral
comparisons are analytical in the note. -/

section Field
variable {R : Type} [Field R]

theorem oscillator_energy_offset (omega k j E0 E : R)
    (h0:E0=omega*(2*k+1))
    (h:E=omega*(2*(k+2*j)+1)) :
    E-E0=4*omega*j := by grind

theorem source_scalar_cancellation
    (P D e n : R)
    (h:D*e=P*n) : D*e-P*n=0 := by grind

theorem airy_potential_coefficient
    (P x c Q : R)
    (h:Q=2*P*x- P*x*(1+c)) :
    Q=P*x*(1-c) := by grind

theorem centered_row_difference
    (n p m z : R)
    (h1:p=n+z) (h2:m=n-z) :
    p+m-2*n=0 := by grind

theorem constant_mesh_balance (N h v : R)
    (h1:N*h^2=1) :
    N*(h*v)^2=v^2 := by grind

theorem airy_gauge_derivative
    (lambda g p phaseDerivative : R)
    (h:lambda*phaseDerivative= -g*p^2) :
    lambda*phaseDerivative+g*p^2=0 := by grind

theorem spectral_jacobian (lambda li E k : R)
    (hi:lambda*li=1) (h:E= -lambda*k) :
    k= -li*E := by grind

end Field

#print axioms airy_potential_coefficient
#print axioms oscillator_energy_offset
#print axioms spectral_jacobian
end LQG.Phenomenology.HybridInflatonBackgroundAirySpectrum

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonCompactSpectralGraphCore

/-! Actual massive background row and weighted graph propagation
coefficients. Polynomial graph estimates and compact spectral
dense dressed domains are analytical in the note. -/

section Field
variable {R : Type} [Field R]

theorem local_oscillator_row_inversion
    (a t u v e f c ci Lf : R)
    (hc:c*ci=1)
    (h:a=t*u+v+e*f-c*Lf) :
    Lf=ci*(t*u+v+e*f-a) := by grind

theorem weighted_graph_exponents (p k j : R) :
    3*(p+2*k)-2*j = 3*p+6*k-2*j := by grind

theorem neighboring_weight_difference
    (x y a b : R)
    (h:x-y=a) :
    b*x-b*y=b*a := by grind

theorem polynomial_moment_step (n r ri u : R)
    (hi:r*ri=1) :
    n*(r*(ri*u))=n*u := by grind

theorem gaussian_weight_factor
    (x eta k : R) :
    -(eta+k)*x^2= -eta*x^2-k*x^2 := by grind

theorem ordered_row_weighting
    (w c u a b : R) (h:c*u=a+b) :
    w*c*u=w*a+w*b := by grind

end Field

#print axioms local_oscillator_row_inversion
#print axioms weighted_graph_exponents
end LQG.Phenomenology.HybridInflatonCompactSpectralGraphCore

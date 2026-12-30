import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonNoncommutingUVClosure

/-! Exact finite renormalization algebra of the original massive
hybrid longitudinal mode coefficient. Full noncommuting compressed
operator domains and cutoff convergence are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Original normalized high-mode frequency. -/
theorem frequency_square (w wi a : R) (h:w*wi=1) :
    w^2-(2*a*wi)^2=w^2-4*a^2*wi^2 := by grind

/-- Exact rationalization of the negative normal-order shift. -/
theorem vacuum_shift_product (a w wi omega : R)
    (h:w*wi=1) (ho:omega^2=w^2-4*a^2*wi^2) :
    (omega-w)*(omega+w)= -4*a^2*wi^2 := by grind

/-- The cancellation after adding a²/w³ is fourth order in the
pair eigenvalue, rather than only a leading Taylor approximation. -/
theorem subtract_leading_exact (a w wi omega : R)
    (h:w*wi=1) (ho:omega^2=w^2-4*a^2*wi^2) :
    (omega-w+2*a^2*wi^3)*(omega+w)^2=
      -8*a^4*wi^5 := by grind

/-- The original unnormalized counterterm component becomes the
square of the congruence-normalized pair coefficient. -/
theorem congruence_counterterm (m mi a : R) (h:m*mi=1) :
    mi^2*(a*mi^2*a)=(mi*a*mi)^2 := by grind

theorem actual_counterterm_factor (G pi v A : R)
    (h:16*G*pi*v=1) :
    (4*G*pi*A)*v*(4*G*pi*A)=G*pi*A^2 := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- High-mode quadratic stability follows from the source gap
and small normalized pair coefficient. -/
theorem high_mode_stability (w a : R) (hw:0<w)
    (h:4*a^2<w^4) : 0<w^4-4*a^2 := by grind

end Ordered

#print axioms vacuum_shift_product
#print axioms subtract_leading_exact
#print axioms congruence_counterterm
#print axioms actual_counterterm_factor
end LQG.Phenomenology.HybridInflatonNoncommutingUVClosure

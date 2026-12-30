import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.DeformedEllipticAdiabaticMatchedBoundary

/-! Exact finite covariance matching and Mehler boundary arithmetic.
The actual infinite Fock operator and nonlocality are analytic. -/

section Field
variable {R : Type} [Field R]

/-- A normalized Gaussian kernel with prescribed ground widths
has cross coupling 2 r sqrt(gL gR)/(1−r²). -/
theorem mehler_cross_solve (x b r : R)
    (hx:x^2=1+b^2) (hr:r*(x+1)=b) :
    b*(1-r^2)=2*r ∨ x+1=0 := by
  by_cases hn:x+1=0
  · exact Or.inr hn
  · left
    have hi:=Field.mul_inv_cancel hn
    grind

theorem mehler_ground_width (g r t : R)
    (h:t*(1-r^2)=1) :
    g*(1+r^2)*t-g=2*g*r^2*t := by grind

theorem boundary_vacuum_solve (a b gin gout inv : R)
    (h:(a+gin)*inv=1) :
    (gout+b^2*inv)*(a+gin)-b^2=gout*(a+gin) := by grind

theorem real_imag_mismatch (s c : R) (h:s^2+c^2=1) :
    (1-s)^2+c^2=2*(1-s) := by grind

theorem phase_alignment (a b c d : R) :
    (a+b)+(c-d)= (a+c)+(b-d) := by grind

end Field

#print axioms mehler_cross_solve
#print axioms mehler_ground_width
#print axioms boundary_vacuum_solve
end LQG.Phenomenology.DeformedEllipticAdiabaticMatchedBoundary

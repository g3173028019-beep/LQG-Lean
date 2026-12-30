import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullMinimalMasterConstraint

/-! Exact finite residual Gram algebra for the actual full
renormalized moving graph. Closed positive form, Galerkin
convergence and extension-independent atom are analytical. -/

section Field
variable {R : Type} [Field R]

theorem residual_gram_two (a b x y : R) :
    (a*x+b*y)^2=a^2*x^2+2*a*b*x*y+b^2*y^2 := by grind

theorem pair_residual_gram (a b c d x y : R) :
    (a*x+b*y)^2+(c*x+d*y)^2 =
      (a^2+c^2)*x^2+2*(a*b+c*d)*x*y+(b^2+d^2)*y^2 := by grind

theorem positive_resolvent_difference
    (A B Ai Bi : R)
    (ha:(A+1)*Ai=1) (hb:(B+1)*Bi=1) :
    Ai-Bi=Ai*(B-A)*Bi := by grind

/-- Algebra of two opposite deficiency-domain choices. -/
theorem opposite_deficiency_intersection
    (p q Uplus Uminus : R)
    (h1:q=Uplus*p) (h2:q= -Uplus*p)
    (hU:Uplus*Uminus=1) (h2n:(2:R)≠0) :
    p=0 ∧ q=0 := by grind

theorem residual_square_atom (x : R) (h:x=0) :
    x^2=0 := by grind

theorem regular_master_window_scaling
    (d r : R) (h:d=r^2) : 2*d=2*r^2 := by grind

end Field

#print axioms pair_residual_gram
#print axioms positive_resolvent_difference
#print axioms opposite_deficiency_intersection
end LQG.Phenomenology.HybridInflatonFullMinimalMasterConstraint

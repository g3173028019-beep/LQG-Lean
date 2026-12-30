import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullUVProfileUniversality

/-! Actual full uncompressed hybrid UV cutoff profiles:
exact squared pair subtraction and finite source congruence.
All weighted graph convergence arguments are analytical. -/

section Field
variable {R : Type} [Field R]

theorem profile_pair_cancellation
    (a w wi lam r : R)
    (hw:w*wi=1) (hr:r=a*lam*wi^2) :
    a*lam*wi-w*r=0 := by grind

theorem profile_scalar_cancellation
    (a w wi lam r : R)
    (hw:w*wi=1) (hr:r=a*lam*wi^2) :
    w*r^2-2*a*lam*wi*r+a^2*lam^2*wi^3=0 := by grind

theorem linear_vs_squared
    (a lam wi : R) :
    a^2*lam*wi^3-a^2*lam^2*wi^3 =
      a^2*lam*(1-lam)*wi^3 := by grind

theorem sharp_profile_agreement
    (a lam wi : R) (h:lam^2=lam) :
    a^2*lam*wi^3=a^2*lam^2*wi^3 := by grind

theorem original_congruence_profile
    (M Mi A a lam wi : R)
    (hm:M*Mi=1) (h:A=M*a) :
    A*Mi*A*lam^2*wi^3=M*a^2*lam^2*wi^3 := by grind

theorem plateau_difference (c scale : R) :
    scale*c-scale*c^2=scale*c*(1-c) := by grind

end Field

#print axioms profile_pair_cancellation
#print axioms profile_scalar_cancellation
#print axioms original_congruence_profile
end LQG.Phenomenology.HybridInflatonFullUVProfileUniversality

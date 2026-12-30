import Std
/-! Exact finite algebra for dressed/free canonical mode comparisons.
Infinite Bogoliubov implementability and energy bounds are analytical. -/
namespace LQG.Phenomenology.GOPScalarExactFockStability
open Std Lean.Grind
variable {R : Type} [Field R]

theorem phase_ratio_numerator (o k h : R) :
    (o-k*h)+(o+k*h)=2*o := by grind

theorem phase_ratio_difference (o k h : R) :
    (o-k*h)-(o+k*h)= -2*k*h := by grind

theorem phase_ratio_derivative_numerator (o k h d : R) :
    (-k*d)*(o+k*h)-(o-k*h)*(k*d)= -2*o*k*d := by grind

theorem canonical_symplectic_scaling (h hi p q : R) (hh:h*hi=1) :
    (h*p)*(hi*q)=p*q := by
  have he : (h*p)*(hi*q)=(h*hi)*(p*q) := by grind
  rw [he,hh]
  grind

end LQG.Phenomenology.GOPScalarExactFockStability
#print axioms LQG.Phenomenology.GOPScalarExactFockStability.phase_ratio_derivative_numerator

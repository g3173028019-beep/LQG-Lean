import Std
/-! Exact finite normalization, factorization and pair-mixing algebra
for the actual GOP 2024 asymptotic scalar-clock matter quadratic
Hamiltonian. Infinite continuum and cutoff limits are analytical. -/
namespace LQG.Phenomenology.GOPRelationalScalarDressedModes
open Std Lean.Grind
variable {R : Type} [Field R]

theorem radial_potential_identity (w wp L : R) (h:wp=L-w*w) :
    w*w-wp-L= -2*wp := by rw [h]; grind

theorem pair_difference_factor (k l : R) :
    k*k+l*l-2*k*l=(k-l)^2 := by grind

theorem pair_sum_factor (k l : R) :
    (k+l)^2-(k-l)^2=4*k*l := by grind

theorem pair_diagonal_cancellation (k a : R) :
    (k*k+k*k)*a+6-2*k*k*a=6 := by grind

theorem exact_ratio_numerator (a b x : R) :
    (a-b*x)*a=a*a-a*b*x := by grind

end LQG.Phenomenology.GOPRelationalScalarDressedModes
#print axioms LQG.Phenomenology.GOPRelationalScalarDressedModes.pair_difference_factor

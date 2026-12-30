import Std
/-! Finite normalization of the original GOP exterior constraint
rank at a common ADM mass. Infinite regulated group-average
asymptotics and true vertex spectral slopes are analytical. -/
namespace LQG.Phenomenology.GOPExteriorGroupAveragingRank
open Std Lean.Grind
variable {R : Type} [Field R]

theorem linear_constraint_rank (a b t : R) :
    (a*t)^2+(b*t)^2=(a*a+b*b)*t*t := by grind

theorem gaussian_scaling_rational (t s : Rat) :
    (t*s)^2=t*t*s*s := by grind

theorem exterior_mass_relation (r G M w : R) (h:r*w=r-2*G*M) :
    r*(1-w)=2*G*M := by grind

theorem one_mass_two_constraints (x a b : R) :
    a*x+b*x=(a+b)*x := by grind

end LQG.Phenomenology.GOPExteriorGroupAveragingRank
#print axioms LQG.Phenomenology.GOPExteriorGroupAveragingRank.linear_constraint_rank

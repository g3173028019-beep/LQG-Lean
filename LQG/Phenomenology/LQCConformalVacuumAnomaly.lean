import Std
/-! Finite rational algebra of the exact LQC kinetic bounce conformal
vacuum trace anomaly response; curvature and conservation derivation,
Hadamard state choice, and complete affine integration are analytical. -/
namespace LQG.Phenomenology.LQCConformalVacuumAnomaly
open Std Lean.Grind

theorem curvature_energy_polynomial (y:Rat) :
    4*y*(y-3)+2*y*(1-y)-(1-y)^2=y*y-8*y-1 := by grind

theorem beta_moment_ratio :
    (9:Rat)*(160/27-2*(10/9)+1)=127/3 := by decide +kernel

theorem anec_coefficient :
    (1:Rat)+(3/2)*(127/3)=129/2 := by decide +kernel

theorem two_point_renorm_lower (a b m:Rat) (ha:0<a)
    (h₀:-m≤ -b/3)
    (h₂:8*a/729-13*b/81≤m) :
    a/135≤m := by grind

theorem universal_scalar_bound_units :
    (24:Rat)^2/(5760*135)=1/1350 := by decide +kernel

end LQG.Phenomenology.LQCConformalVacuumAnomaly
#print axioms LQG.Phenomenology.LQCConformalVacuumAnomaly.two_point_renorm_lower

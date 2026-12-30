import Std
/-! Exact finite common-mass and independent interior spectral
coordinate algebra. The original mixed-graph master-window measure
and spectral theorem are analytical. -/
namespace LQG.Phenomenology.GOPMixedVertexRankRigging
open Std Lean.Grind
variable {R : Type} [Field R]

theorem interior_root (e w : R) (h:e= -w) : e+w=0 := by grind

theorem shifted_spectral_coordinate (e w y : R) (h:y=e+w) :
    e=y-w := by grind

theorem mixed_rank_jacobian (wprime : R) :
    (1:R)*1-0*wprime=1 := by grind

theorem mixed_mass_and_energy_scaling (a x y t : R) :
    (a*(t*x))^2+(t*y)^2=t*t*((a*x)^2+y*y) := by grind

end LQG.Phenomenology.GOPMixedVertexRankRigging
#print axioms LQG.Phenomenology.GOPMixedVertexRankRigging.mixed_rank_jacobian

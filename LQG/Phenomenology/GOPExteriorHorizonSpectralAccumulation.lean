import Std
/-! Finite algebraic factors in the original GOP exterior near-horizon
spectral accumulation. The infinite Jacobi counting theorem is analytical. -/
namespace LQG.Phenomenology.GOPExteriorHorizonSpectralAccumulation
open Std Lean.Grind
variable {R : Type} [Field R]

theorem exterior_row_defect (a r : R) :
    -3*a*r*r= -(3*a)*r*r := by grind

theorem log_mesh_coefficient :
    (1/4:Rat)*4^2=4 := by decide +kernel

theorem hardy_shift :
    (1:Rat)-3/4=1/4 := by decide +kernel

theorem near_horizon_count_factor :
    (1/2:Rat)*(1/2)=1/4 := by decide +kernel

theorem mass_threshold_shell (r G omega M : R)
    (h:2*G*M=r*(1-omega)) :
    r-2*G*M=r*omega := by rw [h]; grind

end LQG.Phenomenology.GOPExteriorHorizonSpectralAccumulation
#print axioms LQG.Phenomenology.GOPExteriorHorizonSpectralAccumulation.mass_threshold_shell

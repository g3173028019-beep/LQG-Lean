import Std
/-! Finite exact algebra of original GOP prescription B vertex
constraint. Infinite Jacobi spectrum and Hardy proof are analytical. -/
namespace LQG.Phenomenology.GOPVertexConstraintSpectrum
open Std Lean.Grind
variable {R : Type} [Field R]

theorem lower_row_defect (a x d : R) :
    (2*a-a*x-d)-(a+a*x)-(a+a*x)= -3*a*x-d := by grind

theorem upper_row_defect (a x d : R) :
    4*a-(2*a-a*x-d)-(a+a*x)-(a+a*x)=d-a*x := by grind

theorem lower_hardy_coefficient (D : Rat) :
    (D*D+3/4)/4=D*D/4+3/16 := by grind

theorem physical_step_hardy_gap :
    (1:Rat)>(1/4:Rat) ∧ ((1:Rat)+3/4)/4>1/4 := by decide +kernel

theorem zero_step_hardy_gap :
    (3/16:Rat)<1/4 ∧ (1/16:Rat)<1/4 := by decide +kernel

theorem exact_band_edge (a : Rat) :
    2*a+2*a=4*a := by grind

end LQG.Phenomenology.GOPVertexConstraintSpectrum
#print axioms LQG.Phenomenology.GOPVertexConstraintSpectrum.lower_row_defect

import Std
/-! Exact finite parameter threshold and vacuum Hamiltonian algebra for
the physical Jordan metric in the two original Brans-Dicke LQC
quantizations. Proper/affine completeness integrals are analytical. -/
namespace LQG.Phenomenology.BrDickeFrameCompleteness
open Std Lean.Grind

theorem jordan_proper_threshold (r:Rat) :
    1 ≤ 3*(r-1)/2 ↔ 5/3≤r := by grind

theorem jordan_null_threshold (r:Rat) :
    1 ≤ (4/3)*(3*(r-1)/2) ↔ 3/2≤r := by grind

theorem beta_proper_factor (r:Rat) :
    3*r*r-25/3=(3*r+5)*(r-5/3) := by grind

theorem beta_affine_factor (r:Rat) :
    3*r*r-27/4=3*(r-3/2)*(r+3/2) := by grind

theorem vacuum_b_coefficient (r f A:Rat) :
    -(A/2)*(3*r*(r-1)*f/2)*f =
      -(3*(r-1)/2)*f*(A*r*f/2) := by grind

theorem exact_late_density_branch (r:Rat) :
    2*(r-1) + 2 = 2*r := by grind

end LQG.Phenomenology.BrDickeFrameCompleteness
#print axioms LQG.Phenomenology.BrDickeFrameCompleteness.beta_proper_factor

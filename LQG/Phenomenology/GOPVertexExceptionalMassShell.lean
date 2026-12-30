import Std
/-! Finite algebra for the exact GOP interior exceptional eigenbranch.
The original Jacobi Schur complement and spectral reach are analytical. -/
namespace LQG.Phenomenology.GOPVertexExceptionalMassShell
open Std Lean.Grind
variable {R : Type} [Field R]

theorem scalar_schur_numerator (lambda b a g : R) :
    lambda-b-a*a*g=(lambda-b)-a*a*g := by grind

theorem high_energy_scale (r ai : R) :
    2*r*ai*ai=2*r*ai^2 := by grind

theorem normalized_scale (r : Rat) (h:r=1) :
    2*r*(1/(4*r*r))^2=1/8 := by rw [h]; decide +kernel

end LQG.Phenomenology.GOPVertexExceptionalMassShell
#print axioms LQG.Phenomenology.GOPVertexExceptionalMassShell.scalar_schur_numerator

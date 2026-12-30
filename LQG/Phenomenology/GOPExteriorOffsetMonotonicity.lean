import Std
/-! Finite normalization identities for original exterior vertex form
and offset boundary comparison. The spectral monotonicity and multiple
sector theorem are analytical. -/
namespace LQG.Phenomenology.GOPExteriorOffsetMonotonicity
open Std Lean.Grind
variable {R : Type} [Field R]

theorem kinetic_square_expansion (a g h : R) :
    a*(g-h)^2=a*g*g+a*h*h-2*a*g*h := by grind

theorem endpoint_link_cancels (a g : R) : a*(g-g)^2=0 := by grind

theorem norm_factor (r x : Rat) :
    (r*x)^2=r*r*x*x := by grind

theorem potential_gap (k rho : Rat) (h:k=2*rho) :
    k+2*rho=4*rho := by rw [h]; grind

end LQG.Phenomenology.GOPExteriorOffsetMonotonicity
#print axioms LQG.Phenomenology.GOPExteriorOffsetMonotonicity.kinetic_square_expansion

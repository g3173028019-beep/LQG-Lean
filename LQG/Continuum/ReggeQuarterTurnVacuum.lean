import Init.Grind
/-! Quarter-turn gravitational holonomy, the shared two-mode zero-point
subtraction and the first mesh correction. -/
namespace LQG.Continuum.ReggeQuarterTurnVacuum
def bern2 (x : Rat) := x^2-x+1/6
def bern4 (x : Rat) := x^4-2*x^3+x^2-1/30
/-- Rotation (y,z)↦(−z,y) flips both traceless quadratic forms,
but not the scalar trace. -/
theorem spin_two (y z : Rat) :
    ((-z)^2-y^2 : Rat) = -(y^2-z^2) ∧ (2*(-z)*y : Rat) = -(2*y*z) ∧
    (-z)^2+y^2=y^2+z^2 := by grind
theorem shifted_grid :
    bern2 (1/2)-bern2 0= -1/4 ∧ bern4 (1/2)-bern4 0=1/16 := by decide +kernel
theorem two_mode_factors :
    (-(1/4:Rat))*(-4)/2=1/2 ∧ (1/16:Rat)*4/24=1/96 := by decide +kernel
#print axioms spin_two
#print axioms shifted_grid
end LQG.Continuum.ReggeQuarterTurnVacuum

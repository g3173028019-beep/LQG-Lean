import Lean
import Std

/-! Finite exponent and true zero-star compact polygon guard for
the compatible native coordinate column. Actual graph and analytic
proof in the companion files. -/
namespace LQG.SpinFoam.NativeCompatibleColumnPressure
open Lean.Grind Std

/-- The two stars are disjoint: if at least one ordinary spin
is zero, equality forced by actual radial vacuum makes both zero. -/
theorem disjoint_star_zero (m n : Int) (h : m=n)
    (hz : m=0 ∨ n=0) : m=0 ∧ n=0 := by
  rcases hz with hm | hn
  · omega
  · omega

/-- On the single-coordinate column each actual reflected half
contains 12N vacuum high triangles and 6N physical weight
powers. Twice the half exponent is -48N. -/
theorem column_exponent (N : Int) :
    12*N*(-5)+2*(6*N) = -48*N := by grind

#print axioms disjoint_star_zero
#print axioms column_exponent
end LQG.SpinFoam.NativeCompatibleColumnPressure

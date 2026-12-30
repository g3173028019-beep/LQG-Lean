import Std.Tactic

/-! Actual polymer scalar finite shifts: positive kinetic form,
finite cell-center gradient error and physical spectral symbol. -/
namespace LQG.Kinematics.KS.GlobalPolymerScalar
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Exact local integration-by-parts identity; the final difference
telescopes when summed over lattice coordinates. -/
theorem kinetic_positive_identity (x y z : R) :
    2*x*(2*x-y-z)=(x-y)^2+(x-z)^2+2*x^2-y^2-z^2 := by
  grind only

/-- Real central-shift symbol in terms of the actual half-angle. -/
theorem shift_symbol (c s : R) (h:c=1-2*s^2) :
    2-2*c=4*s^2 := by
  rw [h]
  grind only

/-- Exact local discrepancy between the polymer cell-center square
and the continuum link square. -/
theorem cell_edge_gradient (x y dx dy : R) :
    (x+dx-y-dy)^2-(x-y)^2 =
    2*(x-y)*(dx-dy)+(dx-dy)^2 := by
  grind only

end LQG.Kinematics.KS.GlobalPolymerScalar

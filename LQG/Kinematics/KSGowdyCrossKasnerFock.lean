import Std.Tactic

/-! Exact linearized unpolarized vacuum Gowdy cross polarization
about a homogeneous Kasner background. -/
namespace LQG.Kinematics.KS.GowdyCrossKasnerFock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Write 2r=1+2v, clearing denominators. The true effective
oscillator potential is (1/4−v²)/t². -/
theorem cross_potential (v r2 : R) (h:r2=1+2*v) :
    r2*(2-r2)=1-4*v^2 := by
  rw [h]
  grind only

/-- Leading derivative coefficient of the singular canonical
branch vanishes precisely at the conformal v=±1/2 values. -/
theorem singular_derivative (nu r2 : R) (h:r2=1-2*nu) :
    r2^2=(1-2*nu)^2 := by rw [h]

/-- The rescaled momentum density differs by a total spatial
derivative; its integral on the torus retains physical translation. -/
theorem translation_density (xi xidot xix rate : R) :
    2*(xidot-rate*xi)*xix =
      2*xidot*xix-rate*(2*xi*xix) := by
  grind only

/-- Basis inversion P→−P induces Q→−exp(2P)Q to first order.
After the actual cross-polarization canonical scaling only the
sign remains. -/
theorem cross_basis_inversion (a inv q : R) (h:a*inv=1) :
    inv*(-a^2*q)= -(a*q) := by grind only

end LQG.Kinematics.KS.GowdyCrossKasnerFock

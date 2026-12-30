import Std.Tactic

/-! Actual time-dependent geometric scaling and canonical quadratic
perturbation under the directional Kasner mode transform. -/
namespace LQG.Kinematics.KS.ControlledKasnerMatter
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The same genuine face/volume link coefficient scales by the
Kasner transverse factors, rather than by a coordinate lapse. -/
theorem time_stiffness (A V si sj sk : R) :
    si*V*(A*sj*sk)^2 = (V*si*sj*sk)*A^2*(sj*sk) := by
  grind only

/-- Momentum shear introduces a mixed term; do not discard it when
putting an observed geometry perturbation in the Fock variables. -/
theorem directional_quadratic (a b u v w y z : R) :
    a*(v*z+w*y)^2+b*(u*y)^2 =
      a*v^2*z^2+(a*w^2+b*u^2)*y^2+2*a*v*w*y*z := by
  grind only

end LQG.Kinematics.KS.ControlledKasnerMatter

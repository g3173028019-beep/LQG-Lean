import Std.Tactic

/-! Vacuum phase of a real scalar attached to measured AL geometry:
exact normal-order coefficient and shape-dependent leading divergence. -/
namespace LQG.Kinematics.KS.GlobalMatterVacuumPhase
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Isotropic geometry changes kinetic, gradient and mass factors
independently. This exact coefficient separates the actual frequency
trace from the mass inverse-frequency trace. -/
theorem isotropic_phase (rk rg rm w inv m2 : R) (h:w*inv=1) :
    (rk-1)*w+(rg-1)*(w^2-m2)*inv+(rm-1)*m2*inv =
      (rk+rg-2)*w+(rm-rg)*m2*inv := by
  have h2 : w^2*inv=w := by
    calc
      w^2*inv=w*(w*inv) := by grind only
      _=w := by rw [h]; grind only
  grind only

/-- The numerator of the second derivative of the vacuum-energy
integrand along volume-preserving diagonal shear. -/
theorem shear_second (x y z : R) :
    2*(x+y)*(x+y+z)-(y-x)^2 =
      (x+y)^2+4*x*y+2*z*(x+y) := by grind only

end LQG.Kinematics.KS.GlobalMatterVacuumPhase

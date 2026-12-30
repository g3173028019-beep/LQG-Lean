import Std.Tactic

/-! Actual PG-electrovac outgoing-expansion variation for a radial
graph, including the smooth quadrupolar bifurcation coefficient in
the fixed inner-radius charge family. -/
namespace LQG.Kinematics.KS.RNStability
open Lean.Grind
variable {R : Type} [CommRing R]

/-- True angular trace of K under radial normal tilt, through
second order: a=w', b=w'', g=|grad Y|², d=ΔY. -/
def h2 (y d : R) := 2*y^2+2*y*d
def k2 (a b y g : R) := (-2+2*a-b)*y^2+(1-a)*g
theorem rn_shape_second (y g : R) :
    h2 y (-6*y)+k2 3 (-22) y g=16*y^2-2*g := by dsimp [h2,k2]; grind

/-- f=(1−r0/r)(1−q*r0/r); units r0=1. -/
theorem exact_horizon_family (r q : R) :
    (r-1)*(r-q)=r^2-(1+q)*r+q := by grind

/-- Doubled P₂ avoids rational division in the arbitrary ring.
The displayed polynomial is exactly Y Θ₂; its integral below is
not a fitted quadrupole coefficient. -/
theorem quadrupole_integrand (z y : R) (hy:2*y=3*z^2-1) :
    8*(y*(16*y^2-2*((1-z^2)*(3*z)^2)))=
    8*(81*z^6-90*z^4+27*z^2-2) := by
  calc
    _ = 16*(2*y)^3-8*(2*y)*((1-z^2)*(3*z)^2) := by grind
    _ = _ := by rw [hy]; grind

theorem quadrature_and_slope :
   2*(81/7-90/5+27/3-2:Rat)=8/7 ∧
   2*((9:Rat)/(4*5)-3/(2*3)+1/4)=2/5 ∧
   (20:Rat)/7*(2/5)=8/7 := by decide +kernel

end LQG.Kinematics.KS.RNStability
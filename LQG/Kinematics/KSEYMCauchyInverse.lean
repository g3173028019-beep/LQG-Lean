import Std.Tactic

/-! Internal spin-one color rotation test and isotropic
Einstein--Yang--Mills pair seen by a genuine Dirac Cauchy projector. -/
namespace LQG.Kinematics.KS.EYMCauchyInverse
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Bloch transport: crossing n=e3 turns (x,y,0) into (-y,x,0).
Undoing it twice is minus the orthogonal projection, not a trace term. -/
theorem helical_square (a b c : R) :
    (-b)^2 + a^2 = (a^2+b^2+c^2)-c^2 := by grind

/-- Quaternion trace gives the gauge-minimized gap for the color
triads E_i=±u T_i: 3+tr Ad(g)=2+4 w². -/
theorem nonabelian_orientation_gap (w x y z : R)
    (h : w^2+x^2+y^2+z^2=1) :
    3+(w^2+x^2-y^2-z^2)+(w^2-x^2+y^2-z^2)+(w^2-x^2-y^2+z^2)
      = 2+4*w^2 := by grind

/-- The true conformal-time YM electric-plus-magnetic density is
conserved on the isotropic ansatz, not a freely chosen background drive. -/
theorem radiation_first_integral (f ft ftt : R)
    (h : ftt = -(2*f^3)) : 2*ft*ftt+4*f^3*ft=0 := by grind

theorem opposite_stress_same (f e : R) :
    (-e)^2+(-f)^4 = e^2+f^4 := by grind

theorem opposite_pseudoscalar (f e : R) :
    (-f)^2*(-e) - f^2*e = -(2*f^2*e) := by grind

theorem electric_orientation (u : R) :
    u*u*u - (-u)*(-u)*(-u)=2*u^3 := by grind

end LQG.Kinematics.KS.EYMCauchyInverse

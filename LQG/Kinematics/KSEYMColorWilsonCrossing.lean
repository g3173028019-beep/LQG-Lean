import Std.Tactic

/-! Fundamental-color Wilson modes along actual homogeneous
Einstein--Yang--Mills time evolution, distinguished from a chiral anomaly. -/
namespace LQG.Kinematics.KS.EYMColorWilsonCrossing
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Middle two spin×color components: sigma_x tau_x+sigma_y tau_y
couples |01> to 2|10>. This is the full real norm of its Wilson block. -/
theorem middle_norm (br bi cr ci d s : R) :
    (d*br-2*s*ci)^2+(d*bi+2*s*cr)^2+
    (d*cr-2*s*bi)^2+(d*ci+2*s*br)^2 =
    (d^2+4*s^2)*(br^2+bi^2+cr^2+ci^2) := by grind

/-- Trace of the actual spatial plaquette made from two unit links
around orthogonal internal axes; all other positive-axis links are trivial. -/
theorem plaquette_trace (c s : R) (h : c^2+s^2=1) :
    c^2+s^2*(c^2-s^2)=1-2*s^4 := by grind

/-- Electric legs carry colors 1,2; only color 3 is magnetic. The
coefficients are those of rho=1/(2g^2) sum (|E|^2+|B|^2). -/
theorem matter_density_num (u z : R) :
    (2*u)^2+(2*u)^2+(4*z^2)^2 = 8*u^2+16*z^4 := by grind

/-- Variation of the reduced YM action: b is transverse scale,
c longitudinal scale, iz inverse squared coordinate edge length. -/
theorem reduced_euler (b2 c cd f ft ftt iz : R) :
    b2*(8*cd*ft+8*c*ftt)+32*c*iz*f^3 =
      8*(c*b2*ftt+cd*b2*ft+4*c*iz*f^3) := by grind

/-- At magnetic release, f'(0)=0, z=f(0) and z2=(b ell)^{-2}.
The second [not the first] normal-link mass derivative is fixed. -/
theorem quadratic_touch (s z z2 ftt : R) (h : ftt = -(4*z^3*z2)) :
    2*s*ftt = -(8*z^3*s*z2) := by grind

end LQG.Kinematics.KS.EYMColorWilsonCrossing

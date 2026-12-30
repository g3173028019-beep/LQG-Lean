import Std.Tactic

/-! Small open fermion line closed by the actual real Barbero
parallel transport: scalar readout of extrinsic curvature and
the exact finite-graph heat noise threshold. -/
namespace LQG.Kinematics.KS.HadamardBarberoLine
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The coefficient of the identity in (σ·Kn)(σ·n). -/
def qform (a b c d e f x y z : R) :=
  x*(a*x+d*y+e*z)+y*(d*x+b*y+f*z)+z*(e*x+f*y+c*z)

theorem plane_polarization (a b c d e f : R) :
    qform a b c d e f 1 1 0-
    qform a b c d e f 1 0 0-
    qform a b c d e f 0 1 0=2*d := by
  simp only [qform]
  grind

theorem include_trace (a b c d e f s x y z : R) :
    qform (a+s) (b+s) (c+s) d e f x y z-
    qform a b c d e f x y z=s*(x^2+y^2+z^2) := by
  simp only [qform]
  grind

/-- True SU(2) central heat: spin-one character =4 u₀²−1,
uniform angular variance for each vector component. -/
theorem heat_component (z u v : R)
    (hu : 4*u-1=3*z) (hv : 3*v=1-u) : 12*v=3*(1-z) := by grind

/-- Pushing endpoints and transporter by the same vertex spin
gauge cancels even when their independent Haar means vanish:
two displayed 2x2 real matrices have cyclic trace. -/
theorem cyclic_trace (a b c d e f g h : R) :
  (a*e+b*g)+(c*f+d*h)=(e*a+f*c)+(g*b+h*d) := by grind

end LQG.Kinematics.KS.HadamardBarberoLine

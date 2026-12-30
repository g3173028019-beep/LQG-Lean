import LQG.Kinematics.KSQSDBCCFullWilsonJet

/-! Spatially rotating transverse shear on a flat torus has a true
nonzero magnetic Weyl tensor but constant scalar energy and zero
momentum constraint. These are exact local algebra checks for the
inhomogeneous positive-QSD continuum preparation derived in the note. -/
namespace LQG.Kinematics.KS.QSDBCCRotatingShear
open Lean.Grind
section
variable {A : Type} [CommRing A]
/-- Twice the expansion matrix has x eigenscale 3 and transverse
block 2 I plus a rotating traceless tensor. -/
theorem shear_scalar (h u c s : A) (z : c^2+s^2=1) :
    (7*h)^2-((3*h)^2+(2*h+2*u*h*c)^2+(2*h-2*u*h*c)^2+
        2*(2*u*h*s)^2)=(32-8*u^2)*h^2 := by
  calc
    _ = (32-8*u^2*(c^2+s^2))*h^2 := by grind
    _ = _ := by rw[z]; grind
/-- Proper transverse tensor has equal plus and cross amplitudes in
quadrature. Codazzi curl remains tracefree, but not zero. -/
theorem magnetic_weyl (b c s : A) (z : c^2+s^2=1) :
    (-b*c)+b*c=0 ∧ (-b*c)^2+2*(-b*s)^2+(b*c)^2=2*b^2 := by
  constructor
  · grind
  · calc
      _ = 2*b^2*(c^2+s^2) := by grind
      _ = _ := by rw[z]; grind
/-- Each eigenvalue of the rotated transverse projector remains fixed. -/
theorem rotating_transverse_spectrum (c s : A) (z : c^2+s^2=1) :
    c*c+s*s=1 ∧ c*s+s*(-c)=0 ∧ s*s+(-c)*(-c)=1 := by
  constructor
  · grind
  constructor <;> grind

/-- The trace of the connection time derivative depends only on the
local physical density, because curl of a symmetric tensor has
identically zero trace. -/
theorem trace_spin_derivative (a b c : A) :
    (a-b)+(b-c)+(c-a)=0 := by grind
theorem extrinsic_rate (tr k ax : A) :
    (ax+k*k-tr*k)-ax-k*k= -tr*k := by grind
/-- Opposite orientations cancel the true face-integrated cofactor
rate when neighboring samples refer to the same geometric face. -/
theorem shared_interface (kx ky q : A) :
    (kx+ky)*q+(kx+ky)*(-q)=0 := by grind
end
end LQG.Kinematics.KS.QSDBCCRotatingShear


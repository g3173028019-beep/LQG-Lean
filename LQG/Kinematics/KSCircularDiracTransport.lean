import Std.Tactic

/-! Screen rotation of an actual circular vacuum torus wave. Positive
square-root tetrad (not the rotating eigenbasis); exact signed angular
connection, scalar density potential and logarithmic independent-mode
Wronskian which forces the bosonic growing coefficient. -/
namespace LQG.Kinematics.KS.CircularDiracTransport
open Lean.Grind
variable {R : Type} [CommRing R]

structure M2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def mul (p q : M2 R) : M2 R :=
  ⟨p.a*q.a+p.b*q.c,p.a*q.b+p.b*q.d,p.c*q.a+p.d*q.c,p.c*q.b+p.d*q.d⟩
def wedge (a b : M2 R) : R := (mul a b).b-(mul b a).b

/-- Angular derivative of H^(1/2), apart from ∂θ; measured in the
single globally periodic material coordinate frame. -/
def dtheta (s C S : R) : M2 R := ⟨-s*S,s*C,s*C,s*S⟩
def invFrame (h s C S : R) : M2 R := ⟨h-s*C,-s*S,-s*S,h+s*C⟩

theorem screen_rotation (h s C S : R) (circle:C^2+S^2=1) :
    wedge (dtheta s C S) (invFrame h s C S)=2*s^2 := by
  calc _ = 2*s^2*(C^2+S^2) := by unfold wedge mul dtheta invFrame; dsimp; grind only
       _ = _ := by rw [circle]; grind only

/-- The W derivative commutes with the frame inverse, so the comoving
gyroscope has no angular rate in this global tetrad. -/
def radial (h s C S : R) : M2 R := ⟨s+h*C,h*S,h*S,s-h*C⟩
theorem fermi_reference (h s C S : R) :
    wedge (radial h s C S) (invFrame h s C S)=0 := by
  unfold wedge mul radial invFrame; dsimp; grind only

/-- Two solutions u=√s(A+B log s): after multiplying the first
derivative by 2√s, the Wronskian loses every log and leaves 2(A D−B C).
In particular proportional real branches alone cannot normalize a mode. -/
theorem logarithmic_flux (a b c d ell : R) :
    (a+b*ell)*(c+d*ell+2*d)-(a+b*ell+2*b)*(c+d*ell)=2*(a*d-b*c) := by
  grind only

end LQG.Kinematics.KS.CircularDiracTransport

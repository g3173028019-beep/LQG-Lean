import Std.Tactic

/-! Exact finite graph symplectic correction in source-trivialized
T*SU(2) under linearized Gauss. The doubled shift is needed at
finite lattice spacing, but vanishes in the smooth continuum scaling. -/
namespace LQG.Kinematics.KS.LinearizedGaussSymplectic
open Lean.Grind

structure V (R : Type) where
  x : R
  y : R
  z : R
variable {R : Type} [CommRing R]
def add (a b : V R) : V R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (c : R) (a : V R) : V R := ⟨c*a.x,c*a.y,c*a.z⟩
def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def bracket (a b : V R) : V R :=
  scale 2 ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

theorem skew_pair (P a b : V R) :
    dot a (bracket P b)= -dot b (bracket P a) ∧
    dot b (bracket P a)=dot P (bracket a b) := by
  simp only [dot,bracket,scale]
  constructor <;> grind only

/-- Twice the exact Darboux shift, avoiding division by two in
the coefficient ring. This is a real SU(2) bracket, not an Abelian
finite cochain symplectic pairing. -/
theorem darbouxsymplectic (P a b p q : V R) :
    dot a (add (scale 2 q) (bracket P b))-
      dot b (add (scale 2 p) (bracket P a)) =
    2*(dot a q-dot b p-dot P (bracket a b)) := by
  simp only [dot,add,scale,bracket]
  grind only

/-- Scaling of the exact finite group correction: source vectors are
one link differential and a two-surface electric flux. -/
theorem magnetic_scale (P a b : V R) (h : R) :
    dot (scale (h^2) P) (bracket (scale h a) (scale h b))=
      h^4*dot P (bracket a b) := by
  simp only [dot,scale,bracket]
  grind only

end LQG.Kinematics.KS.LinearizedGaussSymplectic

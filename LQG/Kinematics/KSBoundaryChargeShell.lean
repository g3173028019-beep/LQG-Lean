import Std.Tactic

/-! Exact flat-end KS shell for a finite asymptotic Euclidean motion.
The adjugate, not the first-order Jacobian, is what turns an actual
diffeomorphism into a *linear* background-exponential label. -/
namespace LQG.Kinematics.KS.BoundaryShell
open Lean.Grind
structure Vec (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr
variable {R : Type} [CommRing R]
def dot (a b : Vec R) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : Vec R) : Vec R := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def dforward (h : R) (u n x : Vec R) : Vec R :=
  ⟨x.x-h*u.x*dot n x,x.y-h*u.y*dot n x,x.z-h*u.z*dot n x⟩
def adjugate (h : R) (u n x : Vec R) : Vec R :=
  ⟨(1-h*dot n u)*x.x+h*u.x*dot n x,(1-h*dot n u)*x.y+h*u.y*dot n x,
    (1-h*dot n u)*x.z+h*u.z*dot n x⟩
def scale (h : R) (x : Vec R) : Vec R := ⟨h*x.x,h*x.y,h*x.z⟩

theorem contracted_forward (h : R) (u n x : Vec R) :
  dot n (dforward h u n x) = (1-h*dot n u)*dot n x := by
  dsimp [dot,dforward]; grind
theorem contracted_adjugate (h : R) (u n x : Vec R) :
  dot n (adjugate h u n x) = dot n x := by
  dsimp [dot,adjugate]; grind
theorem forward_adj (h : R) (u n x : Vec R) :
  dforward h u n (adjugate h u n x) = scale (1-h*dot n u) x := by
  unfold dforward; rw [contracted_adjugate]; dsimp [adjugate,scale]
  congr 1 <;> grind
theorem adj_forward (h : R) (u n x : Vec R) :
  adjugate h u n (dforward h u n x) = scale (1-h*dot n u) x := by
  unfold adjugate; rw [contracted_forward]; dsimp [dforward,scale]
  congr 1 <;> grind
theorem radial_rotation (r : R) (axis n : Vec R) :
    dot n (cross axis (scale r n))=0 := by dsimp [cross,scale,dot]; grind
theorem angular_adjugate (h r : R) (axis n x : Vec R) :
    adjugate h (cross axis (scale r n)) n x =
    ⟨x.x+h*(cross axis (scale r n)).x*dot n x,x.y+h*(cross axis (scale r n)).y*dot n x,
     x.z+h*(cross axis (scale r n)).z*dot n x⟩ := by
  unfold adjugate; rw [radial_rotation]; simp <;> grind

/-- Actual quarter-turns of the center of a compact, gauge-invariant
Wilson circle; reversing the two shell radii gives different centers. -/
def rx (a : Vec Int) : Vec Int := ⟨a.x,-a.z,a.y⟩
def ry (a : Vec Int) : Vec Int := ⟨a.z,a.y,-a.x⟩
theorem reversed_shells :
    ry (rx ⟨0,0,1⟩)=⟨0,-1,0⟩ ∧
    rx (ry ⟨0,0,1⟩)=⟨1,0,0⟩ ∧
    ry (rx ⟨0,0,1⟩) ≠ rx (ry ⟨0,0,1⟩) := by decide
end LQG.Kinematics.KS.BoundaryShell

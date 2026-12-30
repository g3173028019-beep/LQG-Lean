import Std.Tactic

/-! Actual selected four-mode original gravity + scalar-clock
Galerkin witness: opposite inner-area directions on its two
positive-frequency modes. Not an unrestricted-spectrum claim. -/
namespace LQG.Kinematics.KS.QSDClockFourModeAreaDirection
open Lean.Grind
variable {R : Type} [CommRing R]

structure V (R : Type) where
  x : R
  y : R
  z : R
  w : R

def mul (a b : R) (v : V R) : V R :=
  ⟨a*v.y,a*v.x+b*v.z,b*v.y+a*v.w,a*v.z⟩

def scale (s : R) (v : V R) : V R :=
  ⟨s*v.x,s*v.y,s*v.z,s*v.w⟩

def dot (x y : V R) :=
  x.x*y.x+x.y*y.y+x.z*y.z+x.w*y.w

def evenMode (a lam : R) : V R := ⟨a,lam,lam,a⟩

def oddMode (a lam : R) : V R := ⟨a,lam,-lam,-a⟩

def area (d : R) (v : V R) : V R := ⟨d*v.x,0,0,-d*v.w⟩

theorem even_eig (a b lam : R) (h:lam^2=a^2+b*lam) :
    mul a b (evenMode a lam)=scale lam (evenMode a lam) := by
  simp only [mul,evenMode,scale]
  congr 1 <;> grind

theorem odd_eig (a b lam : R) (h:lam^2=a^2-b*lam) :
    mul a b (oddMode a lam)=scale lam (oddMode a lam) := by
  simp only [mul,oddMode,scale]
  congr 1 <;> grind

theorem mode_orthogonal (a lam μ : R) :
    dot (evenMode a lam) (oddMode a μ)=0 := by
  unfold dot evenMode oddMode
  grind only

/-- Exact actual microscopic area cross matrix element; it is
nonzero whenever the endpoint spin readout and E overlap are nonzero. -/
theorem area_cross (a d lam μ : R) :
    dot (evenMode a lam) (area d (oddMode a μ))=2*d*a^2 := by
  unfold dot area evenMode oddMode
  grind only

theorem area_diagonals (a d lam : R) :
    dot (evenMode a lam) (area d (evenMode a lam))=0 ∧
    dot (oddMode a lam) (area d (oddMode a lam))=0 := by
  unfold dot area evenMode oddMode
  grind only

/-- Positive reflection sectors have distinct eigenvalues lam+μ
whenever they are the two positive roots separated by nonzero b.
This subtraction uses no inaccurate scalar square-root derivative. -/
theorem root_difference (a b lam μ : R)
    (hs:lam^2=a^2+b*lam) (ha:μ^2=a^2-b*μ) :
    (lam+μ)*(lam-μ-b)=0 := by grind

end LQG.Kinematics.KS.QSDClockFourModeAreaDirection

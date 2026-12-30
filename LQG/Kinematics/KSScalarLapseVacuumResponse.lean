import Std.Tactic

/-! Actual scalar pair numerator under a nonconstant midpoint
lapse. The leading high-frequency contribution cancels algebraically;
the residual is a true squared momentum-cross contraction. -/
namespace LQG.Kinematics.KS.ScalarLapseVacuumResponse
open Lean.Grind
variable {R : Type} [CommRing R]
structure V (R : Type) where
  x : R
  y : R
  z : R
def add (a b : V R) : V R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def norm2 (a : V R) := dot a a
def cross (a b : V R) : V R :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

theorem pair_spectral_difference (m2 : R) (a b : V R) :
    (m2+norm2 a)*(m2+norm2 b)-(m2-dot a b)^2 =
      m2*norm2 (add a b)+norm2 (cross a b) := by
  cases a
  cases b
  simp only [norm2,dot,add,cross]
  grind only

/-- Midpoint trigonometric decomposition of the two actual lattice
momenta, with the potentially large opposite parts cancelling. -/
theorem midpoint_pair (p c q d : R) :
    (p*c+q*d)+(-p*c+q*d)=2*q*d := by grind only

/-- Constant lapse has exactly no pair channel. -/
theorem opposing_mode (m2 w : R) (a : V R)
    (h:w^2=m2+norm2 a) :
    m2-dot a ⟨-a.x,-a.y,-a.z⟩-w*w=0 := by
  have hdot : dot a ⟨-a.x,-a.y,-a.z⟩= -norm2 a := by
    simp only [dot,norm2]
    grind only
  rw [hdot]
  grind only

end LQG.Kinematics.KS.ScalarLapseVacuumResponse

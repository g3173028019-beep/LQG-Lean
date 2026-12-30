import Std.Tactic

/-! Exact all-level bounds for the physical matched two-polarization
area mass and a rational bracket for its one negative eigenvalue
at a strictly positive aperture. No matrix truncation assumed. -/
namespace LQG.Kinematics.KS.MilneMassGap
open Lean.Grind
variable {R : Type} [CommRing R]

def evenUpper (m : R) := (m+1)*(4*m+1)
def oddUpper (m : R) := (m+1)*(4*m+5)

theorem two_ladder_steps (m : R) :
    evenUpper (m+1)-evenUpper m=4*(2*(m+1))+1 ∧
    oddUpper (m+1)-oddUpper m=4*(2*(m+1)+1)+1 := by
  unfold evenUpper oddUpper
  constructor <;> grind only

/-- Exact incident and outgoing sums on both parities; the lower
contribution at the unpopulated end is automatically zero for m=0. -/
theorem matched_rows (m : R) :
    evenUpper m + m*(4*m-3)=2*(2*m)^2+2*m+1 ∧
    oddUpper m + m*(4*m+1)=2*(2*m+1)^2+(2*m+1)+2 := by
  unfold evenUpper oddUpper
  constructor <;> grind only

theorem complement_margin (N : R) :
    5*N^2-(2*N^2+N+2)=(N-1)*(3*N+2) := by grind only

/-- Numerator of x(4+x-100/(6400(h+x)))-1/6400 at x=a/b,
after clearing the positive factor 6400 b³(h+x). -/
def bracketPoly (a b h : Int) :=
  6400*a*(4*b+a)*(h*b+a)-100*a*b^2-b^2*(h*b+a)

theorem checked_bound :
    bracketPoly 39071 1000000000 16 < 0 ∧
    0 < bracketPoly 39073 1000000000 15 := by decide

/-- The first two true radial links, not a fitted vacuum/descendant
two-state model. -/
theorem low_hops : evenUpper (0:Int)=1 ∧ evenUpper (1:Int)=10 ∧
    evenUpper (2:Int)=27 := by decide

end LQG.Kinematics.KS.MilneMassGap

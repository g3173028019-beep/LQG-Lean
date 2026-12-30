import LQG.Kinematics.KSQSDCleanPrefixRegularScale
/-! Balanced QSD path: strict bond monotonicity, classical peak, curvature
and uniform spacing margins, including the zero-slope isotropic endpoint. -/
namespace LQG.Kinematics.KSQSDCleanPrefixEqualFaces
open Lean.Grind

/-- With n=3p+t, the least-raised selected small spin and the large
spin differ by at least 1 before the final balancing move. -/
theorem last_margin (p j t : Nat) (h : p<j) (ht : t≤2) :
    2 ≤ 4*(j-p)-t := by omega

/-- All unchanged-cut factors in a Heron squared bond are positive.
The single affected factor grows strictly even at the final step. -/
theorem common_bond (v r : Rat) (hv : 1≤v) :
    r*r-v*v < r*r-(v-1)*(v-1) := by grind

def U (a b : Rat) := (a+b)*(a+b)
def B (a b : Rat) := (b-a)*(b-a)
def C (a : Rat) := 4*a*a
def ystar (a b : Rat) := a*a+b*b/3

def prod3 (a b y : Rat) := (U a b-y)*(y-B a b)*(C a-y)
def slope3 (a b y : Rat) :=
    3*y*y-2*(U a b+B a b+C a)*y+
    (U a b)*(B a b)+(U a b)*(C a)+(B a b)*(C a)
def curve3 (a b y : Rat) := 6*y-2*(U a b+B a b+C a)

theorem peak_stationary (a b : Rat) :
    slope3 a b (ystar a b)=0 := by grind [slope3, U, B, C, ystar]
theorem peak_value (a b : Rat) :
    27*prod3 a b (ystar a b) = 4*b*b*(9*a*a-b*b)*(9*a*a-b*b) := by
  grind [prod3, U, B, C, ystar]
theorem peak_curvature (a b : Rat) :
    curve3 a b (ystar a b)= -2*(3*a*a+b*b) := by grind [curve3,U,B,C,ystar]

/-- Q-profile times minus its second cut derivative at the peak,
the square of the two-level signed spectral gap in j² units. -/
theorem gap_squared (a b : Rat) :
    3*(-2*ystar a b*curve3 a b (ystar a b))=4*(3*a*a+b*b)*(3*a*a+b*b) := by
  grind [curve3,U,B,C,ystar]

theorem balanced_difference (ρ : Rat) :
    let a := 1+ρ/6
    let b := 3-ρ/2
    9*a*a-b*b=6*ρ := by grind

theorem global_gap_budget (ρ : Rat) :
    let a := 1+ρ/6
    let b := 3-ρ/2
    3*a*a+b*b=9+(ρ-3)*(ρ-3)/3 := by grind

theorem uniform_gap_slack (ρ : Rat) (h : 0≤ρ) :
    let a := 1+ρ/6
    let b := 3-ρ/2
    12*(1-ρ/3) < 2*(3*a*a+b*b) := by
  have he := global_gap_budget ρ
  have hp := OrderedRing.sq_nonneg (a:=ρ-3)
  dsimp at *
  grind

#print axioms common_bond
#print axioms peak_value
#print axioms gap_squared
#print axioms uniform_gap_slack
end LQG.Kinematics.KSQSDCleanPrefixEqualFaces

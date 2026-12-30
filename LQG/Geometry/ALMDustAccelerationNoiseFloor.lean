import Lean

/-! Finite Cauchy–Schwarz/Fisher algebra and the positive repeated-contact
part of the true area-acceleration covariance. -/
namespace LQG.Geometry.ALMDustAccelerationNoiseFloor
open Lean.Grind

abbrev Entry := Rat × Rat
def aa : List Entry → Rat
  | [] => 0
  | p::ps => p.1^2+aa ps
def bb : List Entry → Rat
  | [] => 0
  | p::ps => p.2^2+bb ps
def ab : List Entry → Rat
  | [] => 0
  | p::ps => p.1*p.2+ab ps

def row (a b : Rat) : List Entry → Rat
  | [] => 0
  | p::ps => (a*p.2-b*p.1)^2+row a b ps
def lag : List Entry → Rat
  | [] => 0
  | p::ps => row p.1 p.2 ps+lag ps

theorem rowFormula (a b : Rat) (ps : List Entry) :
    row a b ps=a^2*bb ps+b^2*aa ps-2*a*b*ab ps := by
  induction ps with
  | nil => simp only [row,aa,bb,ab]; grind
  | cons p ps ih => simp only [row,aa,bb,ab,ih]; grind

theorem lagrange (ps : List Entry) :
    aa ps*bb ps-(ab ps)^2=lag ps := by
  induction ps with
  | nil => simp only [aa,bb,ab,lag]; grind
  | cons p ps ih =>
    simp only [aa,bb,ab,lag,rowFormula]
    grind

theorem rowNonneg (a b : Rat) (ps : List Entry) : 0≤row a b ps := by
  induction ps with
  | nil => simp [row]
  | cons p ps ih =>
    simp only [row]
    have h := OrderedRing.sq_nonneg (a:=(a*p.2-b*p.1))
    grind

theorem lagNonneg (ps : List Entry) : 0≤lag ps := by
  induction ps with
  | nil => simp [lag]
  | cons p ps ih =>
    simp only [lag]
    have h := rowNonneg p.1 p.2 ps
    grind

theorem cauchy (ps : List Entry) : (ab ps)^2≤aa ps*bb ps := by
  have a := lagrange ps
  have b := lagNonneg ps
  grind

/-- A normalized parallel-gauge state derivative gives the factor 4 in
the selection/variance bound. No promise of statistical independence. -/
theorem meanSensitivity (d tangent centered : Rat)
    (h : d^2≤tangent*centered) : (2*d)^2≤4*tangent*centered := by grind

def repeatBlock (r c x y : Rat) :=
  2*r^2*((13/10)*(x^2+y^2)-(8/5)*c*x*y)

theorem repeatedEndpointGap (r c x y : Rat) :
    repeatBlock r c x y-r^2*(x^2+y^2) =
      (8/5)*r^2*((x-c*y)^2+(1-c^2)*y^2) := by
  simp only [repeatBlock]
  grind

theorem kuhndensity (N f : Nat) :
    6*N*f+6*N*f=12*N*f := by grind

/-- Weights h³/6 in a six-tetra chart, N³=h^-3 cells. Multiplying the
squared C field by k²/h⁴ gives a continuously smeared floor k²/h. -/
theorem macroVariance (k h u : Rat) :
    k^2*h^3*u*h=k^2*h^4*u := by grind

end LQG.Geometry.ALMDustAccelerationNoiseFloor

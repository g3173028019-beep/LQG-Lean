import Lean

/-! The 1 x j adjoint holonomy grades and the two genuine old-spin
sectors used by the weak-curvature interference measurement. The
three interpolation polynomials are cleared by their common
denominator and thus do not silently divide at a degenerate spin. -/
namespace LQG.Geometry.ALMScalarExtrinsicFringe
open Lean.Grind

def den (j : Rat) := j*(j+1)*(2*j+1)
def plus (j x : Rat) := j*(x+1)*(x+j+1)
def same (j x : Rat) := -(2*j+1)*(x-j)*(x+j+1)
def minus (j x : Rat) := (j+1)*(x-j)*(x+1)

theorem coupledCasimirs (j : Rat) :
    ((j+1)*(j+2)-j*(j+1)-2)/2=j ∧
    (j*(j+1)-j*(j+1)-2)/2= -1 ∧
    ((j-1)*j-j*(j+1)-2)/2= -(j+1) := by
  constructor
  · grind
  · constructor <;> grind

theorem resolutions (j x : Rat) :
    plus j x+same j x+minus j x=den j := by
  simp only [plus,same,minus,den]
  grind

theorem spectralNodes (j : Rat) :
    (plus j j,same j j,minus j j)=(den j,0,0) ∧
    (plus j (-1),same j (-1),minus j (-1))=(0,den j,0) ∧
    (plus j (-j-1),same j (-j-1),minus j (-j-1))=(0,0,den j) := by
  simp only [Prod.mk.injEq, plus,same,minus,den]
  grind

theorem firstMoment (j x : Rat) :
    j*plus j x - same j x-(j+1)*minus j x=den j*x := by
  simp only [plus,same,minus,den]
  grind

theorem twoGrades (p m sameGrade discarded retained : Rat)
    (h : p+m+sameGrade+discarded=retained) :
    (retained-sameGrade-discarded)/2≤p ∨
    (retained-sameGrade-discarded)/2≤m := by grind

/-- The adjoint link fringe between neighboring original spin sectors
has finite-color phase covariance even if its reference value or
time-dependent visibility is complex. -/
abbrev C := Rat × Rat
def mul (z w : C) : C := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def cj (z : C) : C := (z.1,-z.2)
def sn (z : C) : Rat := z.1^2+z.2^2

theorem calibratedPhase (r w : C) :
    mul (mul r w) (cj r)=(sn r*w.1,sn r*w.2) := by
  simp only [mul,cj,sn,Prod.mk.injEq]
  constructor <;> grind

theorem unitVisibility (r w : C) (hw : sn w=1) :
    sn (mul r w)=sn r := by
  have h : sn (mul r w)=sn r*sn w := by simp only [sn,mul]; grind
  rw [h,hw]
  grind

/-- Signs of the two available one-step channels: reversing which
neighboring old spin is used only conjugates the measured phase. -/
theorem signedQuadrature (r t : Rat) :
    ((r,0) : C).1*t = r*t ∧ -((mul (r,0) (cj (0,t))).2)=r*t := by
  simp only [mul,cj]
  constructor <;> grind

theorem extrinsicResidual (H v s f : Rat) (h : v^2+s*f^2=12*H^2) :
    ((H+(H+v/2)+(H-v/2))^2-(H^2+(H+v/2)^2+(H-v/2)^2))
      -s*f^2/2=0 := by grind

theorem unresolvedShear (H k a b m E : Rat) (h : E-m^2=(m-a)*(b-m)) :
    (6*H^2-k*E)-(6*H^2-k*m^2)= -k*(m-a)*(b-m) := by
  have h' : E=m^2+(m-a)*(b-m) := by grind
  rw [h']
  grind

end LQG.Geometry.ALMScalarExtrinsicFringe

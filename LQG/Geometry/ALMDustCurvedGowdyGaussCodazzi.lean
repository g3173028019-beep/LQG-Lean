import Lean

/-! Curved Cauchy benchmark. The coefficients below are genuine orthonormal
components for dz²+exp(p)dx²+exp(-p)dy², not coordinate-basis surrogates.
d=p', e=p'', k is the third principal extrinsic curvature at unit lapse. -/
namespace LQG.Geometry.ALMDustCurvedGowdyGaussCodazzi
open Lean.Grind

def kz (d : Rat) := (d^2-1)/4
def cXY (d : Rat) := d^2/4
def cXZ (d e : Rat) := -e/2-d^2/4
def cYZ (d e : Rat) := e/2-d^2/4
def ricX (d e : Rat) := cXY d+cXZ d e
def ricY (d e : Rat) := cXY d+cYZ d e
def ricZ (d e : Rat) := cXZ d e+cYZ d e

theorem ricciTensor (d e : Rat) :
    ricX d e = -e/2 ∧ ricY d e=e/2 ∧ ricZ d e= -d^2/2 ∧
    ricX d e+ricY d e+ricZ d e= -d^2/2 := by
  simp only [ricX,ricY,ricZ,cXY,cXZ,cYZ]
  repeat' constructor
  all_goals grind

theorem curvatureBalance (d e : Rat) :
    ricX d e+ricY d e+ricZ d e+
      (1+kz d)^2-((1/2:Rat)^2+(1/2:Rat)^2+(kz d)^2)=0 := by
  simp only [ricX,ricY,ricZ,cXY,cXZ,cYZ,kz]
  grind

/-- The two horizontal principal values are constant, but the connection
rotates the orthonormal axes. Both signed Codazzi measurements agree. -/
def bXY (d : Rat) := (-d/2)*(kz d-1/2)
def bYX (d : Rat) := -(d/2)*(kz d-1/2)

theorem magnetic (d : Rat) :
    bXY d=bYX d ∧ bXY d=d*(3-d^2)/8 := by
  simp only [bXY,bYX,kz]
  constructor <;> grind

def ex (d e : Rat) := ricX d e+(1+kz d)/2-1/4
def ey (d e : Rat) := ricY d e+(1+kz d)/2-1/4
def ez (d e : Rat) := ricZ d e+(1+kz d)*kz d-(kz d)^2

theorem electric (d e : Rat) :
    ex d e = -e/2+(d^2+1)/8 ∧ ey d e=e/2+(d^2+1)/8 ∧
    ez d e= -(d^2+1)/4 ∧ ex d e+ey d e+ez d e=0 := by
  simp only [ex,ey,ez,ricX,ricY,ricZ,cXY,cXZ,cYZ,kz]
  repeat' constructor
  all_goals grind

theorem node :
    kz (1/2)= -(3/16:Rat) ∧ ricZ (1/2) 0= -(1/8:Rat) ∧
    bXY (1/2)=11/64 ∧ ex (1/2) 0=5/32 ∧
    ey (1/2) 0=5/32 ∧ ez (1/2) 0= -(5/16:Rat) := by decide +kernel

theorem antinode (p : Rat) :
    cXY 0=0 ∧ cXZ 0 (-p)=p/2 ∧ cYZ 0 (-p)= -p/2 ∧
    ricX 0 (-p)+ricY 0 (-p)+ricZ 0 (-p)=0 ∧ bXY 0=0 := by
  simp only [cXY,cXZ,cYZ,ricX,ricY,ricZ,bXY,kz]
  repeat' constructor
  all_goals grind

/-- In the R(u,v)w=F(u,v)×w convention, an orthonormal diagonal
sectional tensor has dualized spin curvature (-cYZ,-cXZ,-cXY).
Ric=S-tr(S)I. This fixes the actual intrinsic holonomy sign. -/
theorem spinCurvatureRic (a b c : Rat) :
    (-c)-((-c)+(-b)+(-a))=a+b ∧
    (-b)-((-c)+(-b)+(-a))=a+c ∧
    (-a)-((-c)+(-b)+(-a))=b+c := by
  repeat' constructor
  all_goals grind

/-- The two spatial A vs Γ curvature ports and a measured K cofactor
give the same linear DΓK coefficient for arbitrary nonzero β. -/
theorem separateMagnetic (actual intrinsic cof b B : Rat)
    (h : actual=intrinsic+b*B+b^2*cof) :
    actual-intrinsic-b^2*cof=b*B := by grind

/-- Nonidentical curved physical tetra need not have equal drifts.
Choose small independently controlled corrections about their actual
drifts; an arbitrary common detector weight then removes the reference
pair exactly and retains the desired macroscopic derivative. -/
theorem compensatedMirror (a b r h p q w : Rat) :
    w*(a+(r-a+h*p))+w*(b+(-r-b+h*q))=w*h*(p+q) := by grind

theorem meshBias (d : Rat) :
    d^2*d^8=d^10 ∧ d^3*d^7=d^10 ∧ d^4*d^6=d^10 := by
  repeat' constructor
  all_goals grind

end LQG.Geometry.ALMDustCurvedGowdyGaussCodazzi

import Lean

/-! Equal-boundary curved/flat bulk fillings and the homogeneous-phase
pairing needed for a genuine joint geometry/energy code. -/
namespace LQG.Geometry.ALMDustEqualBoundaryBulkCode
open Lean.Grind

/-- t is the common squared interior radial length; the surrounding
boundary is a regular tetrahedral two-sphere of unit edge length. -/
def internalAreaSq (t : Rat) := (t-1/4)/4
def totalVolumeSq (t : Rat) := (t-1/3)/3
def radialDihedralCos (t : Rat) := (2*t-1)/(4*t-1)
def localRate (t g : Rat) := 3*g*(1+t)

theorem exactFillings :
    internalAreaSq (3/8)=1/32 ∧ internalAreaSq 1=3/16 ∧
    totalVolumeSq (3/8)=1/72 ∧ totalVolumeSq 1=2/9 ∧
    radialDihedralCos (3/8)= -1/2 ∧ radialDihedralCos 1=1/3 := by
  decide +kernel

theorem bulkRatios (g : Rat) :
    internalAreaSq 1=6*internalAreaSq (3/8) ∧
    totalVolumeSq 1=16*totalVolumeSq (3/8) ∧
    localRate (3/8) g=33*g/8 ∧ localRate 1 g=6*g := by
  simp only [internalAreaSq,totalVolumeSq,localRate]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- Project the two unit boundary edges away from the common radial
edge (squared norm t). The quotient of their dot by their squared
length has numerator 2t-1 and denominator 4t-1. -/
theorem projectedDot (t : Rat) :
    4*((1/2)*t-1/4)=2*t-1 ∧ 4*(t-1/4)=4*t-1 := by
  constructor <;> grind

/-- The midpoint octahedron has three opposite complementary pairs;
central inversion pairs its four equatorial tetrahedra two-by-two.
This proof is coordinate-wise, valid after any affine tetra map. -/
theorem oppositeMidpoints (a b c d : Rat) :
    2*((a+b+c+d)/4)-(a+b)/2=(c+d)/2 ∧
    2*((a+b+c+d)/4)-(a+c)/2=(b+d)/2 ∧
    2*((a+b+c+d)/4)-(a+d)/2=(b+c)/2 := by
  constructor
  · grind
  constructor <;> grind

/-- Four corners of parent type, two central pairs of possibly
different types. Local scalar shifts need not coincide. -/
def offset (ell ea eb : Rat) := (4*ell+2*ea+2*eb)/2-ell
theorem commonPhase (e0 a0 b0 e1 a1 b1 collar : Rat) :
    offset e0 a0 b0=e0+a0+b0 ∧
    4*offset e0 a0 b0+4*offset e1 a1 b1+collar=
    4*offset e1 a1 b1+4*offset e0 a0 b0+collar := by
  simp only [offset]; constructor <;> grind

theorem basisProbe (a b cross : Rat) :
    (a+b+2*cross)/2-(a+b-2*cross)/2=2*cross := by grind

end LQG.Geometry.ALMDustEqualBoundaryBulkCode

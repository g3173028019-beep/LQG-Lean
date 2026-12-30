import Std

namespace LQG.Canonical.CubicDustFluxResampling

structure V where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq

def dot (a b : V) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : V) : V := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def add (a b : V) : V := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def gx : V := ⟨4,0,-4⟩
def gy : V := ⟨0,4,0⟩
def gz : V := ⟨0,0,4⟩
def gx2 : V := ⟨0,0,64⟩
def gz2 : V := ⟨64,0,-64⟩
def zero : V := ⟨0,0,0⟩

/-- From scalar/vector quaternion transport q0'=-g·q, q'=g*q0,
g'=0 at the launch, the traced-link fourth derivative has an extra
−4 g·g'' term, not a change in its already calibrated second derivative. -/
def fourth (g g2 : V) := (dot g g)^2-4*dot g g2
theorem trueLoopQuartics :
    fourth gx gx2=2048 ∧ fourth gx zero=1024 ∧
    fourth gz gz2=1280 ∧ fourth gz zero=256 ∧
    fourth gy zero=256 := by decide +kernel

def plaquetteCoeff (a b a2 b2 : V) : Rat :=
    (-2/3)*dot (cross a b) (add (cross a2 b) (cross a b2))
theorem trueFaceSextics :
    plaquetteCoeff gx gy gx2 zero=8192/3 ∧
    plaquetteCoeff gz gy gz2 zero=8192/3 ∧
    plaquetteCoeff gx gz gx2 gz2=0 := by decide +kernel

/-- With HLL f=βℓp²/2 and cV=(f/2)^(3/2), the square of the
continuum integrated-connection coefficient in Q-time is exactly 64. -/
theorem calibrated (f cV : Rat) (h : cV^2=(f/2)^3) : 8*f^3=64*cV^2 := by
  rw [h]
  grind

/-- The radial face has a positive disk r<1/4; the annulus
1/3≤r≤1/2 already outweighs it at alpha=2 pi even if the rest is zero. -/
theorem radialSign :
    (1:Rat)/16-((1/4-1/9)/2)= -1/144 ∧ (-1:Rat)/144<0 := by decide +kernel

/-- The stem alone agrees at first order; the direction-sensitive cubic
and the transverse face average at quadratic order separate later. -/
theorem finiteCoefficients :
    (384:Rat)/12-128/6=32/3 ∧
    ((16:Rat)+16)/3=32/3 ∧ ((32:Rat)+16)/3=16 := by decide +kernel

end LQG.Canonical.CubicDustFluxResampling

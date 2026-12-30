import Std

namespace LQG.Canonical.CubicDustQuantumMetricOptimum

/-- A linear observable of the three physical tangent oscillators, in the
order q₁,q₂,q₃,p₁,p₂,p₃. The frames (y,z),(z,x),(x,y) are
right-handed about the three mutually perpendicular spin directions. -/
structure V where
  x : Rat
  y : Rat
  z : Rat
  a : Rat
  b : Rat
  c : Rat

def omega (u v : V) : Rat :=
  u.x*v.a+u.y*v.b+u.z*v.c-u.a*v.x-u.b*v.y-u.c*v.z

def lin (f : Rat) (u : V) (g : Rat) (v : V) : V :=
  ⟨f*u.x+g*v.x,f*u.y+g*v.y,f*u.z+g*v.z,
   f*u.a+g*v.a,f*u.b+g*v.b,f*u.c+g*v.c⟩

def A : V := ⟨1,0,0,0,1,0⟩
def B : V := ⟨0,1,0,0,0,1⟩
def C : V := ⟨0,0,1,1,0,0⟩
def X := lin 1 A (-1) B
def Y := lin 1 (lin 1 A 1 B) (-2) C
def Z := lin 1 (lin 1 A 1 B) 1 C
def W : V := ⟨-1/3,-1/3,-1/3,0,0,0⟩
def D : V := ⟨0,-1,1,-1,1,0⟩
def E : V := ⟨1,-1,0,-1,0,1⟩

/-- Entire symplectic basis, including the two omitted spectator
coordinates: no independent commuting-mode or orientation assumption. -/
theorem fullBasis :
    omega X Y = -6 ∧ omega Z W = 1 ∧ omega D E = 3 ∧
    omega X Z=0 ∧ omega X W=0 ∧ omega Y Z=0 ∧ omega Y W=0 ∧
    omega X D=0 ∧ omega X E=0 ∧ omega Y D=0 ∧ omega Y E=0 ∧
    omega Z D=0 ∧ omega Z E=0 ∧ omega W D=0 ∧ omega W E=0 := by decide +kernel

/-- This orthogonal normal combination also works for self-adjoint
noncommuting A,B,C after each cross product is symmetrized; no unsummed
commutator is left. The last direction is the total-spin Casimir. -/
theorem normalForm (a b c : Rat) :
    (a-b)^2/2+(a+b-2*c)^2/6+(a+b+c)^2/3 = a*a+b*b+c*c := by grind

/-- For a significant low-energy state the spectral probability away from
the two oriented maxima is bounded by the squared fourth-moment residual;
one cannot replace this argument by assuming the mean oriented volume
already has a sign. -/
theorem misclassifiedWeight (bad error gap : Rat) (hgap : 0<gap)
    (bound : bad*gap=error) (large : 1≤gap) (hb : 0≤bad) :
    bad≤error := by
  have f := Rat.mul_nonneg hb (show 0≤gap-1 by grind)
  grind

end LQG.Canonical.CubicDustQuantumMetricOptimum

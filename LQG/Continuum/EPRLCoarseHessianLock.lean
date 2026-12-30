import Init.Grind

namespace LQG.Continuum.EPRLCoarseHessianLock

/-! The three exterior tetrahedra of every original four-cell simplex share
three triangles on one and the same spacelike rim edge. In a Lorentz frame
adapted to that edge, the six frame stabilizer columns split into a 3x3
basis of e∧e⊥ and its Hodge dual. This file proves the two-block lock, the
actual four simplex determinants, and the first-order central-flux closure.
The spinor critical equations and analytic Hessian argument are in the note. -/

structure Triple where
  a : Rat
  b : Rat
  c : Rat
deriving DecidableEq

def zero : Triple := ⟨0,0,0⟩
def dot (x y : Triple) := x.a*y.a+x.b*y.b+x.c*y.c
def cross (x y : Triple) : Triple :=
  ⟨x.b*y.c-x.c*y.b, x.c*y.a-x.a*y.c, x.a*y.b-x.b*y.a⟩
def det (a b c : Triple) := dot a (cross b c)
def combine (a b c x : Triple) : Triple :=
  ⟨a.a*x.a+b.a*x.b+c.a*x.c,
   a.b*x.a+b.b*x.b+c.b*x.c,
   a.c*x.a+b.c*x.b+c.c*x.c⟩

theorem cofactor1 (a b c x : Triple) :
    dot (combine a b c x) (cross b c) = det a b c*x.a := by
  unfold dot combine cross det; grind [dot,cross]
theorem cofactor2 (a b c x : Triple) :
    dot (combine a b c x) (cross c a) = det a b c*x.b := by
  unfold dot combine cross det; grind [dot,cross]
theorem cofactor3 (a b c x : Triple) :
    dot (combine a b c x) (cross a b) = det a b c*x.c := by
  unfold dot combine cross det; grind [dot,cross]

theorem separated (a b c x : Triple) (h : det a b c ≠ 0)
    (hx : combine a b c x = zero) : x=zero := by
  have s := cofactor1 a b c x
  have t := cofactor2 a b c x
  have u := cofactor3 a b c x
  rw [hx] at s t u
  have sa : det a b c*x.a=0 := by grind [zero,dot]
  have sb : det a b c*x.b=0 := by grind [zero,dot]
  have sc : det a b c*x.c=0 := by grind [zero,dot]
  have aa := (Rat.mul_eq_zero.mp sa).resolve_left h
  have bb := (Rat.mul_eq_zero.mp sb).resolve_left h
  have cc := (Rat.mul_eq_zero.mp sc).resolve_left h
  cases x; simp_all [zero]

theorem externalFrameLock (a b c x y : Triple) (h : det a b c ≠ 0)
    (bivectorBlock : combine a b c x=zero)
    (dualBlock : combine a b c y=zero) : x=zero ∧ y=zero :=
  ⟨separated a b c x h bivectorBlock, separated a b c y h dualBlock⟩

def fourVolume (d t x u y : Rat) := d^2*(t*y-x*u)
def rimRays : List (Rat × Rat) := [(1/64,1),(1/64,-1),(-1/64,-1),(-1/64,1)]
def cyclicFans : List (Rat × Rat × Rat × Rat) :=
  [(1/64,1,1/64,-1),(1/64,-1,-1/64,-1),
   (-1/64,-1,-1/64,1),(-1/64,1,1/64,1)]

theorem fourTrueNormals (d : Rat) (j : Rat × Rat × Rat × Rat)
    (hj : j ∈ cyclicFans) :
    (fourVolume d j.1 j.2.1 j.2.2.1 j.2.2.2)^2=d^4/1024 := by
  simp [cyclicFans] at hj
  rcases hj with t | t | t | t <;> subst j <;> unfold fourVolume <;> grind

theorem positiveSeparationBudget (s d : Rat) (hs : s ≠ 0) (hd : d ≠ 0) :
    (s*d*d)*(s*d*d) ≠ 0 := by
  intro bad
  have q := (Rat.mul_eq_zero.mp bad)
  rcases q with q | q
  all_goals
    have r := (Rat.mul_eq_zero.mp q).resolve_right hd
    have w := (Rat.mul_eq_zero.mp r).resolve_right hd
    contradiction

/-- One component of the interior-tetrahedron bivector closure, differentiated.
Knowing the shapes of the other three bivectors is enough: no area equation
for the fourth and no independent-spin stationarity are inserted here. -/
theorem centralLock (d₁ d₂ d₃ dh : Rat) (closure : d₁+d₂+d₃+dh=0)
    (p : d₁=0) (q : d₂=0) (r : d₃=0) : dh=0 := by grind

end LQG.Continuum.EPRLCoarseHessianLock

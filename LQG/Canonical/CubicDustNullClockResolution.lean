import Std
namespace LQG.Canonical.CubicDustNullClockResolution

/-- A discrete spectral approximation. No energy variance need exist in
the continuum application of the weighted first-moment estimate. -/
structure Bin where
  weight : Rat
  energy : Rat
  re : Rat
  im : Rat

def chord (b : Bin) := (b.re-1)*(b.re-1)+b.im*b.im

def average (f : Bin → Rat) : List Bin → Rat
  | [] => 0
  | b :: bs => b.weight*f b+average f bs

theorem phaseChord (b : Bin) (circle : b.re*b.re+b.im*b.im=1) :
    chord b=2*(1-b.re) := by dsimp [chord]; grind

/-- From the individual unit-circle phase estimate 1-cos(x) <= |x|
to the weighted norm estimate. This is just the finite algebra of the
spectral theorem, not construction of the HLL self-adjoint operator. -/
theorem spectralFirstMoment (s : Rat) (xs : List Bin)
    (hp : ∀ b ∈ xs, 0 ≤ b.weight ∧ chord b ≤ 2*s*b.energy) :
    average chord xs ≤ 2*s*average Bin.energy xs := by
  induction xs with
  | nil => simp [average]
  | cons b bs ih =>
    have hb := hp b (by simp)
    have ht : ∀ q ∈ bs, 0 ≤ q.weight ∧ chord q ≤ 2*s*q.energy := by
      intro q hq
      exact hp q (by simp [hq])
    have hscaled := Rat.mul_le_mul_of_nonneg_left hb.2 hb.1
    have htail := ih ht
    simp only [average]
    calc
      b.weight*chord b+average chord bs ≤
          b.weight*(2*s*b.energy)+2*s*average Bin.energy bs := by grind
      _ = _ := by grind

/-- Clearing hbar in the joint Brown scaling: actual elapsed time is eps*T
and total rest energy is eps*e. -/
theorem rescaledBudget (eps d t : Rat) :
    2*(eps*t)*(eps*d) = 2*t*d*eps*eps := by grind

/-- For b(A)=A/(1+A), the exact finite increment is positive on a
growing area, independently of the size of the clock energy. -/
theorem boundedAreaStep (x dx : Rat) (h : 1+x≠0) (h' : 1+(x+dx)≠0) :
    ((x+dx)/(1+(x+dx))-x/(1+x))*(1+x)*(1+(x+dx))=dx := by
  grind

#print axioms spectralFirstMoment
#print axioms boundedAreaStep
end LQG.Canonical.CubicDustNullClockResolution

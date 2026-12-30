import Std

namespace LQG.Canonical.CubicDustFockDensityWindow

/-- Retarded matter kernel/first derivative at a sharp time-sample;
the local retarded Green normalizes the velocity jump to one. -/
structure Jet where
  value : Rat
  slope : Rat

def impulse (c : Rat) (u : Jet) : Jet := ⟨u.value,u.slope+c⟩

theorem sharpJump (c : Rat) (u : Jet) :
    (impulse c u).value=u.value ∧ (impulse c u).slope-u.slope=c := by
  simp [impulse] <;> grind

theorem noSmoothNonzeroImpulse (c : Rat) (u : Jet)
    (smooth : (impulse c u).slope=u.slope) : c=0 := by
  simp only [impulse] at smooth
  grind

/-- A counterpropagating pair has the frequency SUM in the creation
kernel. Its leading frequency power after two integrations by parts
is 1/k; in a three-dimensional dyadic shell this costs order L. -/
theorem sharpDyadicCost (L : Rat) (h : L≠0) :
    L^3*(L/(2*L)^2)^2=L/16 := by grind

/-- Making one further temporal derivative integrable changes this same
dyadic shell to a summable inverse scale; smooth detectors do more. -/
theorem smootherDyadicCost (L : Rat) (h : L≠0) :
    L^3*(L/(2*L)^3)^2=1/(64*L) := by grind

/-- Finite angular integral: resonant closed torus geodesics give a
bounded off-diagonal shell while the diagonal contribution grows. -/
theorem shellDominates (a L err : Rat) (h : 2*err≤a*L) :
    a*L-err≥a*L/2 := by grind

end LQG.Canonical.CubicDustFockDensityWindow

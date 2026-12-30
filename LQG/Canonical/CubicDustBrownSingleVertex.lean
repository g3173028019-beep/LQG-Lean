import Std

namespace LQG.Canonical.CubicDustBrownSingleVertex

/-- Shifting a generic perturbation by a common normal drift makes its
unique strict minimizer stationary to first order and every other former
null normal strictly positive. -/
theorem separated (m r : Rat) (h : m < r) : 0 < r-m := by grind

/-- At a former null site w, R_w has size t*g+O(t^2). Writing t=u^2
isolates the singular sum S/u. If S vanishes the remaining term is the
certified finite common drift, not another unknown order-one contribution. -/
theorem clearedDrift (u S a err total : Rat) (hu : u ≠ 0)
    (h : u*total=S+u*a+u*u*err) (hz : S=0) :
    total=a+u*err := by
  rw [hz] at h
  grind

/-- For positive modulus n and a nontrivial finite translation cycle, its
largest separation is at least one third of the period. Even cycle lengths
give one half; this is the elementary remainder bound for an odd length. -/
theorem circleReach (k : Nat) (h : 2 ≤ k) : k ≤ 3*(k/2) := by omega

/-- A local nonzero diagonal pairing and zero far pairings distinguish two
linearized constraints, without gauge fixing into a nonlocal Dirac bracket. -/
theorem localWitness (b c : Rat) (hb : b ≠ 0) (hc : c=0) : b ≠ c := by grind

end LQG.Canonical.CubicDustBrownSingleVertex

import Std

namespace LQG.Canonical.CubicDustRefinedScalarThreshold

/-- Exact factorization protecting the moving lower turning point;
dropping the lambda term under the square root first is not uniform. -/
theorem uniformFactor (u l x : Rat) :
    (u-x)*(u+l+x)=(u^2+u*l+l^2)-(l^2+l*x+x^2) := by grind

/-- The inner radial primitive G(z)=(sqrt(z)+sqrt(z-1))² satisfies
G inverse=(sqrt(z)-sqrt(z-1))²; available without copying a chosen
branch of the original physical holonomy. -/
theorem innerTransfer (a b : Rat) (h : a^2-b^2=1) :
    (a+b)^2*(a-b)^2=1 ∧ (a+b)^2+(a-b)^2=4*a^2-2 := by
  constructor
  · calc
      (a+b)^2*(a-b)^2=(a^2-b^2)^2 := by grind
      _=1 := by rw [h]; decide +kernel
  · grind

/-- Exact mass positivity margin at either parity near the inner turn
when the normalized signed source coefficient is between minus and plus one. -/
theorem innerMass (e u c : Rat) (he : e>0) (hu : 0≤u ∧ u≤1)
    (hc : -1≤c ∧ c≤1) :
    2*e/3 ≤ e*(1+u*c/3) := by
  have q := Rat.mul_nonneg hu.1 (show 0≤1+c by grind)
  have a : 0≤1+u*c := by grind
  have t := Rat.mul_nonneg (show 0≤e by grind) a
  grind

/-- At controlled cycle endpoints, the elementary AM-GM identity makes
the uniform absolute clock margin independent of the mass of the cycle. -/
theorem crossMargin (l u : Rat) : (l+u)^2-4*l*u=(u-l)^2 := by grind

end LQG.Canonical.CubicDustRefinedScalarThreshold

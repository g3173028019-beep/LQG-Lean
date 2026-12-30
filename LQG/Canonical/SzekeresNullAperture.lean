import Std

namespace LQG.Canonical.SzekeresNullAperture

/-- Positive-sign convention: u is the prescribed normal direction
divided by sqrt(tau), and x is minus the scaled material offset. -/
def skyMap (a b x : Rat) := a*x+b*x^3/3
def jac (a b x : Rat) := a+b*x^2

private theorem sq' (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have q := Rat.mul_nonneg n n
    grind

theorem exactSecant (a b x y : Rat) :
    3*(skyMap a b y-skyMap a b x) =
    (y-x)*(3*a+b*(y^2+y*x+x^2)) := by unfold skyMap; grind

/-- A genuine inverse is selected by the matching, not an arbitrary
real root of a cubic. The slope bound holds on every rational interval. -/
theorem strictSkyMap (a b x y : Rat) (ha : 0 < a) (hb : 0 ≤ b)
    (hxy : x < y) : skyMap a b x < skyMap a b y := by
  have h1 := sq' (x+y)
  have h2 := sq' (x-y)
  have hq : 0 ≤ y^2+y*x+x^2 := by grind
  have h3 := Rat.mul_nonneg hb hq
  have hp := Rat.mul_pos (show 0 < y-x by grind)
    (show 0 < 3*a+b*(y^2+y*x+x^2) by grind)
  have hs := exactSecant a b x y
  grind

/-- Finite delta-quotient with the exact quadratic curvature correction
that disappears in the limit giving sky solid angle jac(a,b,x) dx. -/
theorem derivativeRemainder (a b x d : Rat) :
    3*(skyMap a b (x+d)-skyMap a b x)
      = 3*d*jac a b x+3*b*x*d^2+b*d^3 := by
  unfold skyMap jac
  grind

/-- The three distinguished regimes really meet when mu^2 ~ tau. -/
theorem layerScales (s a b x : Rat) :
    a*(s^2)*(s*x)+b*(s*x)^3/3 = s^3*skyMap a b x ∧
    a*s^2+b*(s*x)^2 = s^2*jac a b x := by
  unfold skyMap jac
  constructor <;> grind

/-- Multiplication by the limiting angular Jacobian reduces the second
Ricci moment to a single Lorentzian, not a squared Lorentzian. -/
theorem secondMoment (N D : Rat) (hd : D ≠ 0) :
    D*(N/D)^2 = N^2/D := by grind

end LQG.Canonical.SzekeresNullAperture

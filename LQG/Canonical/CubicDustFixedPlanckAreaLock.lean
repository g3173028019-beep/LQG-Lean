import Std

namespace LQG.Canonical.CubicDustFixedPlanckAreaLock

def detGram (x y z : Rat) : Rat :=
  1-x^2-y^2-z^2+2*x*y*z

/-- Exact local sum of squares: |z|≤1/2 gives
2*(1-det G) ≥ x²+y²+z² near the orthogonal frame. -/
theorem gramCoercivityIdentity (x y z : Rat) :
    2*(1-detGram x y z)-(x^2+y^2+z^2) =
    (x-2*y*z)^2+(1-4*z^2)*y^2+z^2 := by
  unfold detGram
  grind

/-- One opposite pair: A,B are the two fixed positive face norms,
d their Euclidean dot, and |a-b|²=A²+B²-2d. -/
theorem opposedDefect (a b d : Rat) :
    (a+b)^2-(a^2+b^2-2*d) =
    (a^2+b^2+2*d)-(a-b)^2 := by grind

/-- h=x^4, delta=sqrt(h)=x². An area-angle squeezing with widths
x³ and x obeys the original Planck cell; both new slow widths are x.
O(h²) in the physical Hamiltonian leaves O(delta) in its unitary. -/
theorem mixedScales (x : Rat) :
    x^3*x=x^4 ∧ x^2*x=x^3 ∧ (x^4*x^2)*x^2=(x^4)^2 := by
  constructor
  · grind
  constructor <;> grind

/-- Correcting the scaled action by delta times a nonresonant
primitive removes its entire oscillatory force, not the DC term. -/
theorem corrector (r osc rem slow e d : Rat)
    (h : slow=r+osc+d*rem) (g : e=osc+d*rem) :
    slow-e=r := by grind

/-- Completing the square in the moment estimate. -/
theorem varianceBound (a b : Rat) :
    a^2+b^2-2*a*b=(a-b)^2 := by grind

end LQG.Canonical.CubicDustFixedPlanckAreaLock

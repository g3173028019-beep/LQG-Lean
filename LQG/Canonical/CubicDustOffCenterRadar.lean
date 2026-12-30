import Std

/-! Late null-radar return between two actual marked dust worldlines.
The hyperbolic distance of the limiting tubes retains a transverse
clock-dependent calibration even though each local limit is Milne. -/
namespace LQG.Canonical.CubicDustOffCenterRadar

/-- Twice cosh(distance) times the positive product of upper-half
space heights, before dividing. Horizontal separation is squared. -/
def chord (z w x y : Rat) := (z-w)^2+x^2+y^2+2*z*w
theorem heightIdentity (z w x y : Rat) :
    chord z w x y=z^2+w^2+x^2+y^2 := by unfold chord;grind

/-- For equal radii write half the proper horizontal chord as x.
Then exp(distance)=(sqrt(1+x²)+x)². Check both reciprocal and the
ray's time-ratio equation without an inverse-cosh numerical solver. -/
theorem flightRatio (x a : Rat) (h : a^2=1+x^2) :
    (a+x)^2*(a-x)^2=1 ∧ (a+x)^2+(a-x)^2=2*(1+2*x^2) := by
  constructor <;> grind

/-- For a reciprocal immediate return the two limiting factors
multiply. This reading requires no common distant clock offset. -/
theorem radarRatio (te tm tr r : Rat) (go : tm=r*te) (back : tr=r*tm) :
    tr=r^2*te := by grind

theorem directionGap (ce cg h₁ h₂ dx dy : Rat) :
    (ce^2*h₁*h₂*(dx^2+dy^2)-cg^2*h₁*h₂*(dx^2+dy^2)) =
      (ce-cg)*(ce+cg)*h₁*h₂*(dx^2+dy^2) := by grind

/-- Weak-gradient large-baseline bound: the relative speed correction
is 8/9 at order q²; two optical powers double it, a round trip has four. -/
theorem relativeCoefficients :
    (16/27:Rat)/(2/3)=8/9 ∧ 2*(8/9:Rat)=16/9 ∧ 4*(8/9:Rat)=32/9 := by
  constructor <;> grind

#print axioms heightIdentity
#print axioms flightRatio
#print axioms radarRatio
#print axioms directionGap
#print axioms relativeCoefficients
end LQG.Canonical.CubicDustOffCenterRadar

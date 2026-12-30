import Std

/-! Exact general-β wall equations. The Jost signs and the invisible
branch at an actual parameter are certified in the companion replay. -/
namespace LQG.Canonical.CubicDustSelectiveTransparency

/-- Hessian from all nine graph resonances, at the true wall saddle.
D=6(1+B)d=13B−3 avoids any convention about inverse denominators. -/
theorem saddleHessian (b : Rat) :
    18*(1+b)*(-16+48*b) +
      3*(-22+10*b)*(13*b-3) -
      8*(13*b-3)^2 = -2*(7*b-9)^2 := by grind

theorem hyperbolicRate (b : Rat) :
    36*(1+b)^2-(13*b-3)^2=(9-7*b)*(19*b+3) := by grind

/-- Clearing the common positive denominator in
the general width and the residual central frequency ratio. -/
theorem rootRatio (d : Rat) :
    (1-d^2)=(1-d)*(1+d) := by grind

/-- The exact two peak profiles d+σ(1−d²)/(cosh x+σd). -/
theorem peakNumerator (x d s : Rat) (h : s^2=1) :
    d*(x+s*d)+s*(1-d^2)=d*x+s := by grind

/-- Squared algebraic frequency (1−d)/(9(1+d)) clears exactly. -/
theorem equivalentFrequency (b : Rat) :
    6*(1+b)-(13*b-3)=9-7*b ∧
    6*(1+b)+(13*b-3)=19*b+3 := by constructor <;> grind

#print axioms saddleHessian
#print axioms hyperbolicRate
end LQG.Canonical.CubicDustSelectiveTransparency

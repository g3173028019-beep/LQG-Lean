import Init.Grind
/-! Algebraic identities in the uniform radial oscillation argument for
the original uncut Lorentzian simplex. Finite field laws only. -/
namespace LQG.Continuum.EPRLReggeCriticalRapidityTightness

theorem pairLogNumerator (b x y : Rat) :
  x*(1-b*y)-y*(1-b*x)=x-y := by grind

theorem realNilpotentCurrent (g x y : Rat) :
  (g*x+y)^2+(x-g*y)^2=(1+g^2)*(x^2+y^2) := by grind

theorem principalTopDerivativeBound (j : Rat) :
  5*j*(j-1)-(2*j+1)*(j+1)=(j-3)*(3*j+1)+2 := by grind

theorem criticalRawExponent : 8*4+2*2=36 := by decide
theorem smallAreaPowerSplit (u v : Rat) :
  (u-v)*(u+v)=u^2-v^2 := by grind

end LQG.Continuum.EPRLReggeCriticalRapidityTightness

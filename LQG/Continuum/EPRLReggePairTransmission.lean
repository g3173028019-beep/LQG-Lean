import Init.Grind
namespace LQG.Continuum.EPRLReggePairTransmission

/-- Weighted splitting into total and relative complex rays, in one
Cartesian component. Separate use on both axes gives the vector identity. -/
theorem channelSeparation (a b q v : Rat) :
  a*(q+b*v)^2+b*(q-a*v)^2=
  (a+b)*q^2+(a*b)*(a+b)*v^2 := by grind

theorem oppositeWidths (x y g : Rat) :
  (x+y)^2+g^2*(x-y)^2=4*x*y+(1+g^2)*(x-y)^2 := by grind

theorem squaredKernelNumerator (x y : Rat) : (2*x*y)^2=4*(x*y)^2 := by grind

/-- Rational point of the actual relative boost factor: e^u=2, g=4/3. -/
theorem matchedPowerAtMeasuredRapidity :
  (1+(1+(4/3:Rat)^2)*(3/4:Rat)^2)=41/16 ∧
  ((16/41:Rat)^2)=256/1681 := by decide +kernel

end LQG.Continuum.EPRLReggePairTransmission

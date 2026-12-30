import Init.Grind
namespace LQG.Continuum.NullHingeScalarEnergyWidth

/-- The two crease combs have opposite scalar Ricci but squared readout. -/
theorem cellContrast (x y : Rat) :
  (x-y)^2=((x-1)^2+(y-1)^2)-2*(x-1)*(y-1) := by grind

theorem fourthDerivativeFactor (a x y : Rat) :
  (a*x/2-a*y/2)^2=a^2/4*(x^2+y^2-2*x*y) := by grind

theorem centralTriangleNorm :
  2*(1-(1:Rat)+1/3)=2/3 := by decide +kernel

theorem halfPitchExcess (a : Rat) :
  a^2/2*((2/3:Rat)/(1/2)-1)=a^2/6 := by grind

theorem adjacentTrianglePartition (u : Rat) :
  (1-u)+(1-(1-u))=1 := by grind

theorem actualMarkedSlopeJump :
  (-(1/512:Rat)/2)-(1/512:Rat)/2=-(1/512:Rat) := by decide +kernel

end LQG.Continuum.NullHingeScalarEnergyWidth

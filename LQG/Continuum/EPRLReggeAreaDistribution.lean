import Init.Grind
namespace LQG.Continuum.EPRLReggeAreaDistribution

theorem densityNormalization : ((1:Rat)^5-0^5)/10=1/10 := by decide +kernel

theorem cumulativeFactor (b : Rat) :
   1-(1-2*b)^5=10*b-40*b^2+80*b^3-80*b^4+32*b^5 := by grind

theorem firstMoment : (1/4:Rat)*(1/5-1/6)*10=1/12 := by decide +kernel

theorem fixedEndpointFactor (a b : Rat) :
   (1-a^5)+(a^5-b^5)=1-b^5 := by grind

end LQG.Continuum.EPRLReggeAreaDistribution

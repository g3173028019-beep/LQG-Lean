import Init.Grind
namespace LQG.Continuum.EPRLReggeFullCurvatureResponse

theorem atFiveQuarters :
    (1:Rat)-(3-2*(5/4:Rat))^5=31/32 := by decide +kernel

theorem crossoverMedianIdentity (c b : Rat) (hr : 3-2*b=c) :
    1-(3-2*b)^5=1-c^5 := by grind

/-- Upper-intermediate estimate is also sufficient for the first absolute moment. -/
theorem upperFirstMoment :
    (-71:Rat)+1/2+12-(5:Rat)*(7/4)+17/100 = -67-8/100 := by decide +kernel

end LQG.Continuum.EPRLReggeFullCurvatureResponse

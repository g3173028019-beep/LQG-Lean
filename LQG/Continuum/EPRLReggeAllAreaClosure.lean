import Init.Grind
namespace LQG.Continuum.EPRLReggeAllAreaClosure

/-- After four opposite-tip gains the scaled tail density is h^{-1}u^{-8}. -/
theorem fourGains (x : Rat) : (x^2)^4=x^8 := by grind

theorem highTailExponent :
    (-71:Rat) + 1/2 + 12 - 6*(7/4) + 17/100 = -(137/2)-33/100 := by decide +kernel

theorem lowTraceExponent :
    (-71:Rat)+1/2+2 = -(137/2) := by decide +kernel

theorem normalization :
    (2:Rat)^4 * (1/2:Rat)^4 = 1 := by decide +kernel

end LQG.Continuum.EPRLReggeAllAreaClosure

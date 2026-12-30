import Init.Grind
namespace LQG.Continuum.EPRLReggeNormalGramLaw

theorem polytope : (160:Rat)*(1/2)^5/5=1 := by decide +kernel

theorem medianGramSquare : 1/(1-(3/8:Rat)^2)=64/55 := by decide +kernel

theorem trueTanh :
    ((15/424:Rat)+15/256)/(1+(15/424:Rat)*(15/256))=10200/108769 := by
  decide +kernel

end LQG.Continuum.EPRLReggeNormalGramLaw

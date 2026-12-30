import Init.Grind
namespace LQG.Continuum.EPRLReggeBoundaryHelstrom

theorem secondOpening : (1/2:Rat)-1/21=19/42 := by decide +kernel

theorem oldEndpoint : (2048:Rat)*(25/48)*((1/21:Rat)^2-(1/32:Rat)^2)=
    (14575/10584:Rat) := by decide +kernel

theorem otherEndpoint : (2048:Rat)*(25/48)*((19/42:Rat)^2-(1/32+2/512:Rat)^2)=
    (146972575/677376:Rat) := by decide +kernel

end LQG.Continuum.EPRLReggeBoundaryHelstrom

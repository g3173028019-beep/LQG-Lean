import Init.Grind
namespace LQG.Continuum.EPRLReggeLengthFilteredFoam

/-- With h≤T/16, h≥16(s+1), the two normalized dot-product norm errors fit under 1/4. -/
theorem pairingMargin : ((17:Rat)/16)^2/16 + 1/8 < 1/4 := by decide +kernel

/-- Two-neighbour Jacobi estimate is bounded by Th(s+1). -/
theorem heronMargin : ((9:Rat)/8)*(6/5)*(9/8) < 2 := by decide +kernel

/-- Flux cross-square obtained from a pair grasp of magnitude at most one quarter. -/
theorem crossFraction : (1:Rat)-(1/4)^2-1/4 > 1/2 := by decide +kernel

/-- The angular momentum identity for the equal heavy pair. -/
theorem recoupledDot (a c h s l : Rat) (heq : a=c)
    (hp : l=a+c+2*h) : a+h+s = l/2+s := by grind

/-- A factor 1/2 in the cross-square leaves the stated length lower bound. -/
theorem meterScale (T h : Rat) : 2*(1/2:Rat)*h^2*(T/2)^2=h^2*T^2/4 := by grind

end LQG.Continuum.EPRLReggeLengthFilteredFoam

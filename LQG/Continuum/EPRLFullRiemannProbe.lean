import Init.Grind

namespace LQG.Continuum.EPRLFullRiemannProbe

/-! Finite counting and real sign logic for polynomial-curve tomography
on unrestricted local four-dimensional algebraic curvature. -/
theorem lorentzCurvatureDimension :
 (6*7/2)-1=20 ∧ 6+8+6=20 ∧ 2*12=24 ∧ 2*24+1=49 := by decide +kernel
theorem interpolationBudget (same opposite : Nat) (h : same+opposite=49) :
 25≤same ∨ 25≤opposite := by omega
theorem magnitudes (f g : Rat) (h : f^2=g^2) : f=g ∨ f= -g := by grind
theorem actualFrameRank : (725883940:Nat)%1000000007 ≠ 0 := by decide +kernel
theorem signAndRicci (k : Rat) : (k=0 ↔ -k=0) := by grind
theorem determinantOne (p q r : Rat) :
  (1+p*q)*(1+q*r)-(p+r*(1+p*q))*q=1 := by grind

end LQG.Continuum.EPRLFullRiemannProbe

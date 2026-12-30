import Init.Grind

namespace LQG.Continuum.EPRLRelationalPositionContrast

/-! Two distinguishable outcomes of the same actual internal position
readout, with the very same external weak-curvature preparation. -/
def yA : Rat := 1/3
def yB : Rat := 9/32
def ds (anchorY : Rat) := -2*anchorY*(yB-yA)
theorem readings :
  ds 1=5/48 ∧ ds 0=0 ∧ ds (1/4)=5/192 ∧ ds (1/3)=5/144 := by decide +kernel
theorem regularSegment :
  (851/1698693120:Rat)>0 ∧ (81/268435456:Rat)>0 ∧
  (-133073520528317279/251364191077033574400:Rat)≠0 := by decide +kernel

def loA : Rat := 2586088/1000000000
def hiA : Rat := 2586089/1000000000
def loB : Rat := 2312255/1000000000
def hiB : Rat := 2312256/1000000000

theorem nonconstantSlope : (hiB<loA) ∧ (loA-hiB)/(yA-yB)>5257/1000000 :=
 by decide +kernel

def approx7 (x : Rat) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040
def above7 (x : Rat) := approx7 x+x^8/40320/(1-x/9)

/-- Inverting the relative two prepared amplitudes makes the argument of
the exponential small and positive; geometric positive remainder bound. -/
theorem sameExternalMark :
  0<800*(loA-hiB) ∧ 800*(hiA-loB)<1 ∧
  12449/10000 < approx7 (800*(loA-hiB)) ∧
  above7 (800*(hiA-loB)) < 12450/10000 := by decide +kernel

end LQG.Continuum.EPRLRelationalPositionContrast

import Init.Grind

/-! Polynomial approach to Cartan coincidences and trivalent spin
triangle degeneration in the genuine unmeasured refined UV region.
This certifies the remaining power budget, not full radial domains. -/
namespace LQG.Continuum.EPRLShrinkingUVSeparation
abbrev Q := Rat

def eps : Q := 1/4000
def eta : Q := 1/4000

/-- The S4 envelope supplies eps/2 before mixing with the 9/10
radial weight. Summing magnetic defects costs 2 eps. -/
theorem perHighLinkLoss :
 2*eps+(9/10)*(eps/2)=(49/20)*eps := by decide +kernel

/-- Near-pole Gauss volume gains require one-half minus defect growth
and half the triangle-margin scale. The closure moment threshold
is still strictly above the typical quantum fluctuation. -/
theorem momentAndAxisSlack :
 (1/2:Q)-eps-(9/20)>0 ∧
 (1/2:Q)-eps-eta/2>0 ∧ eta<(9/20:Q) := by decide +kernel

theorem totalWorstLoss :
 72*(49/20)*eps+48*((3/2)*eps+(3/4)*eta)=711/10000 ∧
 (4/25:Q)-711/10000=889/10000 ∧
 (889/10000:Q)>2/25 := by decide +kernel

end LQG.Continuum.EPRLShrinkingUVSeparation

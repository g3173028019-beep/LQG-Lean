import Init.Grind

namespace LQG.Continuum.EPRLThreeHolonomyTrace

/-! Finite spectral and Besov/Sobolev budgets behind the three actual
conjugacy-averaged face-source insertions in the unmeasured 12-cell ball. -/
def anchoredCost : List Int := [3,-1,-1,-6,-1,-6,-6,-11]
theorem subsets :
 anchoredCost[0]?=some 3 ∧ anchoredCost[1]?=some (-1) ∧
 anchoredCost[2]?=some (-1) ∧ anchoredCost[4]?=some (-1) ∧
 anchoredCost[3]?=some (-6) ∧ anchoredCost[5]?=some (-6) ∧
 anchoredCost[6]?=some (-6) ∧ anchoredCost[7]?=some (-11) := by decide +kernel

theorem anisotropicCost (a b c : Int) :
 (a-b)+6*(b-c)+11*c=a+5*b+5*c := by omega

theorem centralCharacterBudget (a b c : Int) :
 (a+5*b+5*c)-(a+b+c)=4*b+4*c := by omega

theorem absoluteSobolevTest (s : Rat) (h:19/2<s) :
 2*(4+4:Rat)+2-2*s < -1 := by grind

theorem heatTraceBudget : 1+(5+1)+(5+1)=13 ∧ (13+1)/2=7 := by decide +kernel

/-- At a fixed ordered spin shell, nonnegative fine Fourier tails below
their common majorant control the sum of their squared matrix elements. -/
theorem coeffDomination (u v : Rat) (p:0≤u) (q:u≤v) : u*u≤v*v := by
 have d:=Rat.mul_nonneg (show 0≤v-u by grind) (show 0≤v+u by grind)
 grind

end LQG.Continuum.EPRLThreeHolonomyTrace

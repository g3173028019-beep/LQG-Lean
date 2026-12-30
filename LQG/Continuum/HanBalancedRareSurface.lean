import Init.Grind
/-! Physical-box six-face center-bubble signal at balanced fugacity.
Arithmetic certificates support the all-tuning lower bound. -/
namespace LQG.Continuum.HanBalancedRareSurface
theorem two_first_square (t : Rat) :
    56*(14*t^2-23*t+10)=(28*t-23)^2+31 := by grind
theorem two_second_square (t : Rat) :
    236*(59*t^2-90*t+63)=(118*t-90)^2+6768 := by grind
theorem true_positive_margin : (6768/236:Rat)>28 := by decide +kernel
theorem transfer_resistance (physOpp physCross : Rat) (h : physOpp+4*physCross=2) :
  physOpp=2-4*physCross := by grind
theorem boost_three_types :
    7/12-(1/3:Rat)=1/4 ∧ 7/12-(7/24:Rat)=7/24 := by decide +kernel
#print axioms two_first_square
#print axioms true_positive_margin
end LQG.Continuum.HanBalancedRareSurface

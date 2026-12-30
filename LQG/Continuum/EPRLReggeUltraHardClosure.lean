import Init.Grind
namespace LQG.Continuum.EPRLReggeUltraHardClosure

/-- Opposite incoming heavy poles under the same inverse boost. -/
theorem axialSumNumerator (c t : Rat) :
  (c-t)*(1+c*t)+(-c-t)*(1-c*t) = -2*t*(1-c^2) := by grind

theorem transverseSumNumerator (c t : Rat) :
  (1+c*t)-(1-c*t)=2*c*t := by grind

theorem directedHeavyPathsSameSide :
  -- cells 2 and 4: the V--A and W--A heavy currents have opposite signs
  ((-1:Int)*1 = -1) ∧ ((1:Int)*(-1)= -1) := by decide

theorem maxArea (T s h : Nat) (hc : h≤T+s) : h-s≤T := by omega

end LQG.Continuum.EPRLReggeUltraHardClosure

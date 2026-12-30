import Init.Grind
namespace LQG.Continuum.EPRLReggeTwoLengthSelection

/-- The two otherwise fluctuating principal readings have a deterministic product. -/
theorem readings (u v x r : Rat) (h₁ : u*r=x) (h₂ : v=4*x*r) :
    u*v=4*x^2 := by grind

/-- Exact target readings have only the positive geometric area branch x=1/2. -/
theorem target (x : Rat) (hx : 0≤x) (hm : 4*x^2=1) : x=1/2 := by
  have hp : (2*x-1)*(2*x+1)=0 := by grind
  rcases Rat.mul_eq_zero.mp hp with h | h <;> grind

theorem firstTargetAngle : (1:Rat) - 1/(4*(17/64:Rat)) = 1/17 := by decide +kernel

end LQG.Continuum.EPRLReggeTwoLengthSelection

import Std
namespace LQG.Canonical.CubicDustNullClock
theorem null_factor (k w : Rat) :
    ((-6)*k^2)^2-(4*(-k^2*w))^2=k^4*(36-16*w^2) := by grind
theorem first_contact (k : Rat) : k^4*(36-16*((3:Rat)/2)^2)=0 := by grind
theorem volume_kick (k s d : Rat) :
    (36*(k+s)^4-16*d^2)-(36*k^4-16*d^2)=
    144*k^3*s+216*k^2*s^2+144*k*s^3+36*s^4 := by grind
theorem normalized_kick (k kappa : Rat) : 144*k^3*(kappa/4)=36*kappa*k^3 := by grind
theorem opposite_readings (x t : Rat) : x^2=(-x)^2 ∧ (x+t)^2-(-x+t)^2=4*x*t := by constructor <;> grind
end LQG.Canonical.CubicDustNullClock

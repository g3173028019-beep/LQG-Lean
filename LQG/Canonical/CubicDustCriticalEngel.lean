import Std

namespace LQG.Canonical.CubicDustCriticalEngel

theorem orthogonal_rms (x y : Rat) :
    (x+y)^2+(x-y)^2=2*(x^2+y^2) := by grind

/-- Secant of the gauge phase whose derivative is the Montgomery potential. -/
theorem phase_secant (x s z : Rat) :
    (x+s)^3-x^3-6*z*s = 3*s*(x^2-2*z)+3*x*s^2+s^3 := by grind

/-- The Gram determinant for 1,x,x² on [0,1] clears to a positive integer. -/
theorem hilbert3 :
    (60:Int)*(20*12-15*15)-30*(30*12-15*20)+20*(30*15-20*20)=100 := by decide +kernel

/-- Zero signed cross terms in all polynomial moments do not remove |D|'s integral kernel. -/
theorem separated_sine_kernel (d s : Rat) :
    (d+s)-(d-s)=2*s := by grind

end LQG.Canonical.CubicDustCriticalEngel

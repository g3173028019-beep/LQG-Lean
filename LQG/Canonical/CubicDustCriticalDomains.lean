import Std

namespace LQG.Canonical.CubicDustCriticalDomains

/-- The reduced Brown--Kuchar shape barrier, after the radial and angular rescalings. -/
theorem radial_barrier (z : Rat) :
    4 - 27*z*(1-z)^2 = (1-3*z)^2*(4-3*z) := by grind

/-- Q(X)=sum of its three principal minors; evaluate it on uI+[x]_cross. -/
theorem pulse_quad (u x y z : Rat) :
    (u*u-(-z)*z)+(u*u-(-x)*x)+(u*u-(-y)*y)
      = 3*u^2+x^2+y^2+z^2 := by grind

/-- Common tensor constraint normal form; Hilbert-space domain assertions are in the note. -/
theorem translated_quadratic (r k g : Rat) :
    (k+g*r^2)^2 = k^2+2*k*g*r^2+g^2*r^4 := by grind

/-- An angular packet at the limiting interior turning well has r^2=K/(3|g|). -/
theorem inner_clock_ratio (K gr2 : Rat) (h : 3*gr2=K) :
    3*(-K+gr2) = -2*K := by grind

end LQG.Canonical.CubicDustCriticalDomains

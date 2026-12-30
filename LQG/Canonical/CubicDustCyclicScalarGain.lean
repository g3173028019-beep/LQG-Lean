import Std

namespace LQG.Canonical.CubicDustCyclicScalarGain

/-- The true checkerboard transport differs from one half of the
homogeneous logarithmic radius rate by one signed positive clock term. -/
theorem transportSplit (B y : Rat) :
    (1+B)*(1-2*y)-2*B=(1-2*(1+B)*y)-B := by grind

/-- Local dust mass odd term after imposing the actual homogeneous
energy shell f=B(lambda*x^2+e/x), including its sign. -/
theorem localMass (x B l e f : Rat) (hx : x≠0) (hb : B≠0)
    (hs : f=B*(l*x^2+e/x)) :
    f/(3*B*x)-l*x=(e-2*l*x^3)/(3*x^2) := by rw [hs]; grind

/-- Cubic turn factor and the modulus/complement of the complete
elliptic integral in the logarithmic gain. -/
theorem turningIdentity (x lo hi : Rat) :
    (x-lo)*(hi-x)*(x+lo+hi)
    = -x^3+(lo^2+lo*hi+hi^2)*x-lo*hi*(lo+hi) := by grind

theorem ellipticPair (lo hi : Rat) :
    (hi^2-lo^2)+(2*hi*lo+lo^2)=hi*(hi+2*lo) := by grind

/-- Strict Jensen gap after averaging sin^2 in the elliptic integral. -/
theorem jensenGap (t : Rat) :
    2*(1+t+t^2)-(1+4*t+t^2)=(1-t)^2 := by grind

/-- At the borderline upper turn hi^2=2*C/(3*l), the original
positive dust energy equals C*hi/3; the static energy comparison then
gives e_border^2=e_cap^2/2 (handled without inserting irrational roots). -/
theorem boundaryEnergy (c l hi : Rat) (h : 3*l*hi^2=2*c) :
    3*(c*hi-l*hi^3)=c*hi := by grind

theorem halfCapSquared (l x hi : Rat) (h : hi^2=2*x^2) :
    2*(l*x^2*hi)^2=(2*l*x^3)^2 := by grind

end LQG.Canonical.CubicDustCyclicScalarGain

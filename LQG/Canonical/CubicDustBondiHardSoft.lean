import Std

namespace LQG.Canonical.CubicDustBondiHardSoft

/-- Denominator-cleared unit-sphere double divergence of the electric
memory potential F(x)=(1-x)log(1-x), where x=n.v, z=|v|^2. -/
theorem sphereBalance (x z : Rat) :
    (z-x^2)^2-4*x*(z-x^2)*(1-x)+(6*x^2-2*z)*(1-x)^2 =
    (1-z)^2-(1+3*x)*(1-x)^3 := by grind

/-- The first non-translation coefficient in the massive Coulomb
kernel is a trace-free quadrupole. -/
theorem quadraticHard (a b c : Rat) :
    6*(a^2+b^2)-2*(a^2+b^2+c^2)=4*(a^2+b^2)-2*c^2 := by grind

/-- Ring-current (vx,vy,vz) second moment diag(A,A,0), with the
third observation direction squared z; unit direction x+y+z=1. -/
theorem toroidalCharge (a x y z : Rat) (hu : x+y+z=1) :
    6*a*(x+y)-4*a=2*a*(1-3*z) := by grind

/-- Leading fixed-speed harmonic coefficients at l=2,4, from
Legendre orthogonality of the lower polynomial terms. -/
theorem resolvedMultipoles :
    (6:Rat)*(2/15)=4/5 ∧ (15:Rat)*(8/315)=8/21 := by decide +kernel

end LQG.Canonical.CubicDustBondiHardSoft

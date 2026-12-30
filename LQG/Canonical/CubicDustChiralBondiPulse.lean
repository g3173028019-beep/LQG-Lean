import Std

namespace LQG.Canonical.CubicDustChiralBondiPulse

/-- A quadratic tilt is blind to direction. The relativistic
retarded denominator restores an odd polarization moment. -/
theorem pairedRetardation (b y : Rat)
    (h₁ : 1+b*y ≠ 0) (h₂ : 1-b*y ≠ 0)
    (h₃ : 1-b^2*y^2 ≠ 0) :
    ((-y)/(1+b*y)+y/(1-b*y))/2 = b*y^2/(1-b^2*y^2) := by grind

/-- The longitudinal coordinate in the retarded first moment removes
the odd-z term of an even rotating mass profile. -/
theorem crossMoment (s c x y z w : Rat) :
    ((-s*x-c*z)+(-s*x+c*z))/2*s*c*w^3*x*y^2 =
    -s^2*c*w^3*x^2*y^2 := by grind

/-- The squared cylindrical radius of a straight particle trajectory
grows like radius^2 + time^2 speed^2, despite nonzero angular momentum. -/
theorem freeOrbitRadius (x y t w : Rat) :
    (x-t*w*y)^2+(y+t*w*x)^2=(x^2+y^2)*(1+t^2*w^2) := by grind

/-- With positive conformal factor, the prescribed weights preserve
the squared tilt exactly, in the constraint equations. -/
theorem conformalSpeed (a e j : Rat) :
    a^4*(a^8*e)^2*j^2=(a^10*e*j)^2 := by grind

end LQG.Canonical.CubicDustChiralBondiPulse

import Std

namespace LQG.Canonical.CubicDustBondiRadiation

/-- With flat initial metric and traceless vector extrinsic curvature
the normal energy contains no term linear in this tilt. -/
theorem energyConstraint (h m eta z2 : Rat) :
    ((3*h)^2-(3*h^2+(m*eta)^2*z2))/2 =
      3*h^2-(m*eta)^2*z2/2 := by grind

/-- Transverse-traceless projector on the plane perpendicular to the
observer: squared Frobenius norm of the TT part of w ⊗ w. -/
theorem tangentProjector (x y : Rat) :
    ((x^2-y^2)/2)^2+((y^2-x^2)/2)^2+2*(x*y)^2 =
      (x^2+y^2)^2/2 := by grind

/-- Normalized full-sphere integral of the squared memory pattern.
Integrals of 1,t^2,t^4 over [-1,1] are 2,2/3,2/5. -/
theorem angularCoefficient :
    2*((2:Rat)-2*(2/3)+2/5)/2=16/15 := by decide +kernel

/-- Radiation-energy lower bound after stripping A^2/(pi^2 G R). -/
theorem energyCoefficient :
    (1/32:Rat)*(1/4)*(16/15)*(1/2)=1/240 := by decide +kernel

/-- Differentiating the finite-range plane average:
N(u)=u^2 J(u)/2 and J'(u)=-S(u)/u. -/
theorem pulseDerivative (u j jp s : Rat) (hu : u*jp= -s) :
    2*(u*j+(u^2/2)*jp)-2*u*j= -u*s := by grind

end LQG.Canonical.CubicDustBondiRadiation

import Std

/-! Exact coefficients of the physical homogeneous HLL normal variational
equation about a periodic two-equal shear. The global Jost certificate
is the accompanying rational interval computation. -/
namespace LQG.Canonical.CubicDustShearFloquet

/-- All S₁, S₂ and mixed S₃ resonances are included; at β²=3/13 their
Hessian transverse to the two-equal wall is an exact negative square. -/
theorem fullWallHessian (c : Rat) :
    -12-16*c-8*(2*c^2-1)= -4*(1+2*c)^2 := by grind

/-- y=p/(1+p); this is the numerator of the smooth decaying part
of the scattering potential after clearing the squared denominator. -/
theorem jostPotential (y a : Rat) :
    8*a*(y-y^2)*(1-2*y+2*y^2)+16*(y-y^2)^2 =
    8*a*(y-3*y^2+4*y^3-2*y^4)+16*(y^2-2*y^3+y^4) := by grind

theorem jostDenominator (y : Rat) :
    (1-2*y+2*y^2)^2=1-4*y+8*y^2-8*y^3+4*y^4 := by grind

/-- Coefficients of D² on a monomial after extracting y^n, where
D=y(1-y)∂y. Written with n algebraic so both core and linear terms survive. -/
theorem frobeniusCore (m y : Rat) :
    m^2*(1-y)^2-m*y*(1-y)=
    m^2-m*(2*m+1)*y+m*(m+1)*y^2 := by grind

def phaseNorm (x y : Rat) : Rat := x^2+y^2

theorem fourPhysicalPhases :
    phaseNorm 1 0=1 ∧ phaseNorm (-21/29) (-20/29)=1 ∧
    phaseNorm (-11/61) (-60/61)=1 ∧ phaseNorm (-12/37) (-35/37)=1 := by
  decide +kernel

#print axioms fullWallHessian
#print axioms frobeniusCore
end LQG.Canonical.CubicDustShearFloquet

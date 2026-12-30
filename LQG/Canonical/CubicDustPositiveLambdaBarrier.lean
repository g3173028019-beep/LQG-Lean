import Std

namespace LQG.Canonical.CubicDustPositiveLambdaBarrier

/-- alpha=kappa*rho0/12, lambda=Lambda/3. The material scale obeys
ell''=-alpha/ell²+lambda*ell-(2/3)shearSq*ell. The lambda potential
must be subtracted from the escape energy before testing it. -/
theorem conservedPotentialDerivative (ell vel acc alpha lambda shearSq : Rat)
    (ha : ell^2*acc = -alpha+lambda*ell^3-(2/3)*shearSq*ell^3) :
    ell^2*(vel*acc)+alpha*vel-lambda*ell^3*vel =
      -(2/3)*shearSq*ell^3*vel := by
  calc
    _=vel*(ell^2*acc)+alpha*vel-lambda*ell^3*vel := by grind
    _=_ := by rw [ha]; grind

/-- At static radius rs, alpha=lambda*rs³ and twice the barrier
depth is 3lambda*rs². Cubing removes the fractional exponents. -/
theorem staticDiscriminant (rs lambda : Rat) :
    (3*lambda*rs^2)^3-27*(lambda*rs^3)^2*lambda=0 := by grind

/-- At an event normalized to ell=1, H is the local volume rate /3
and rho is already kappa times the actual proper matter density.
Lambda cancels from the local curvature expression, not its barrier. -/
theorem escapeCurvature (H rho lambda scalar shearSq : Rat)
    (hc : rho=scalar+6*H^2-2*shearSq-6*lambda) :
    2*(rho/12)+lambda-H^2 = (scalar-2*shearSq)/6 := by rw [hc]; grind

/-- In dimensionless bound-comparison variables z=e*ell/alpha,
eta=lambda*alpha²/e³, z at the first turn is less than 4/3 if
eta≤1/8. The endpoint potential polynomial is already negative. -/
theorem shortMargin : (2:Rat)-2*(4/3)+(1/8)*(4/3)^3 = -10/27 := by decide +kernel
theorem slopeMargin : (2:Rat)/(4/3)^2-2*(1/8)*(4/3)=19/24 := by decide +kernel

/-- The directly observable discriminant has dimensions of inverse
length to the sixth power; lambda must scale along with density. -/
theorem scaleDiscriminant (b m lambda h : Rat) :
    (2*(b^2*m)+b^2*lambda-(b*h)^2)^3-27*(b^2*m)^2*(b^2*lambda) =
    b^6*((2*m+lambda-h^2)^3-27*m^2*lambda) := by grind

end LQG.Canonical.CubicDustPositiveLambdaBarrier

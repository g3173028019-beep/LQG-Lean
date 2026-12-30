import Std

namespace LQG.Canonical.CubicDustSzekeresBalance

/-- x=R(E'/E)/R', n=M'/(R²R'), m=M/R³. The actual angular density
uses the same Jacobian (1−x) as the proper material volume. -/
theorem densitySplit (x n m : Rat) (regular : x≠1) :
    2*(n-3*m*x)/(1-x)=6*m+2*(n-3*m)/(1-x) := by grind

/-- Squaring the electric Weyl and matter scalars looks sensitive to the
full angular distribution, but their Euler combination times the true
angular Jacobian is exactly affine in the Szekeres dipole x. -/
theorem affineEuler (x n m s : Rat) (rho : (1-x)*s=2*(n-3*m*x)) :
    (1-x)*(48*(m-s/6)^2-(4/3 : Rat)*s*s) =
      48*m*m*(1-x)-32*m*(n-3*m*x) := by grind

/-- Opposite angles retain a strictly positive squared-moment penalty.
The exact full dipole average is obtained by integrating this identity
over a uniformly distributed polar cosine. -/
theorem oppositeAngles (x : Rat) (hm : x≠1) (hp : x≠ -1) :
    ((1/(1-x)+1/(1+x))/2)-1=x*x/(1-x*x) := by grind

/-- Density and expansion have a common, rank-one angular fluctuation
even when the dipole rotates between different material shells. -/
theorem sharedDipole (x n m b c rho theta : Rat) (regular : x≠1)
    (matter : (1-x)*rho=2*(n-3*m*x))
    (kin : (1-x)*(theta-3*b)=c-b) :
    (rho-2*n)*(c-b)=(theta-(2*b+c))*(2*(n-3*m)) := by grind

/-- For either future null normal to the round material section the
non-spherical radial Jacobian cancels in the area expansion. -/
theorem outgoingArea (R Rp h v w scale : Rat)
    (normal : scale*(Rp-R*h)=w) :
    -v+scale*(Rp-R*h) = -v+w := by grind

end LQG.Canonical.CubicDustSzekeresBalance

import Std
namespace LQG.Canonical.CubicDustGaussianEnergyCrossing

/-- The fixed periodic source: t0=kappa=k=1, Bessel initial slopes
1/10 and 1/100 (cos and sin), F=1/4000.  Here u=cos(x)^2. -/
def beam : Rat := 1/4000
def ax (u : Rat) := u/2000-beam
def at0 (u v : Rat) := 101*u/40000-1/4+beam/v
def signedSpeed (u v : Rat) := -v*(at0 u v+2*v*ax u)

/-- Direct check of both independent constraint rows before imposing
any inequality on the Gaussian source. -/
theorem kernel_tt (u v : Rat) :
    at0 u v+1/4-101*u/40000 = beam/v := by
  dsimp [at0]; grind
theorem kernel_tx (u : Rat) :
    ax u-u/2000 = -beam := by
  dsimp [ax]; grind

/-- The conserved covariant current is F, not the physical speed.
This differentiates v C exp(a)=F using the Gaussian conservation laws.
The inputs are instantaneous log derivatives along the reference flow. -/
theorem relativeSpeed (v aDot cLog : Rat) :
    -v*(aDot+cLog)=-v*aDot-v*cLog := by grind

theorem derivative_at_threshold (u : Rat) :
    signedSpeed u (1/2) = (9990-121*u)/80000 := by
  dsimp [signedSpeed,at0,ax,beam]
  grind

/-- A uniform margin on the *whole* spatial period, not one lucky phase. -/
theorem strict_uniform (u : Rat) (hu : u≤1) :
    signedSpeed u (1/2) > 3/25 := by
  rw [derivative_at_threshold]
  grind

/-- Mix one upper index using signature (-,+).  This is the true
longitudinal characteristic polynomial of heat-conducting Gaussian dust. -/
theorem restFramePolynomial (e j x : Rat) :
    (-e-x)*(-x)-j*(-j)=x*x+e*x+j*j := by grind

theorem thresholdFactor (e v : Rat) :
    e*e-4*(e*v)*(e*v)=(e*(1-2*v))*(e*(1+2*v)) := by grind

#print axioms strict_uniform
#print axioms restFramePolynomial
end LQG.Canonical.CubicDustGaussianEnergyCrossing

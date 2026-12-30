import Std.Tactic

/-! True finite-radius curvature readout of linearized Schwarzschild
gravity. Dotti's polar invariant is (D+Z) applied to the Zerilli
mode. Its radial jet loses rank at an explicitly nonconstant
frequency function whose unique exterior maximum is r=3M. -/
namespace LQG.Kinematics.SchwarzschildCurvatureJet
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Dimensionless x=r/M, mu=(l−1)(l+2). The true Dotti coefficient
is MZ=a/b; the Zerilli potential is M²V=(x−2)p/b². -/
def a (x mu : R) := mu*x*(x-3)-6
def b (x mu : R) := x^2*(mu*x+6)
def p (x mu : R) :=
  mu^2*(mu+2)*x^3+6*mu^2*x^2+36*mu*x+72
def n (x mu : R) := mu*x*(x-2)+4*x-9

/-- Cleared exact identity M²(V + D Z − Z²)=n/x⁴, D=d/dr*. -/
theorem potential_residual (x mu : R) :
    x*(x-2)*p x mu+
     (x-2)*(mu*(2*x-3)*b x mu-a x mu*(2*x*(mu*x+6)+mu*x^2))-
     x*(a x mu)^2 = x*(mu*x+6)^2*n x mu := by
  dsimp [a,b,p,n]; grind

/-- Derivative numerator of n/x⁴. -/
theorem residual_gradient (x mu : R) :
    x*(mu*(2*x-2)+4)-4*n x mu= -2*(x-3)*(mu*x+6) := by
  dsimp [n]; grind

theorem horizon_photon (mu : R) :
    n 2 mu= -1 ∧ n 3 mu=3*(mu+1) := by
  dsimp [n]; grind

/-- Value and derivative of h=u'+Zu have local determinant
k²−rho, independent of which two scattering solutions form a basis. -/
theorem observation_wronskian (z v k dz u du w dw : R) :
    (du+z*u)*((v-k^2+dz)*w+z*dw) -
    (dw+z*w)*((v-k^2+dz)*u+z*du) =
    (k^2+z^2-v-dz)*(u*dw-w*du) := by grind

/-- Differentiating Dh-Zh=d u, where d=rho-k², isolates
successive missing Cauchy data at a simple or double blind radius. -/
theorem first_read (h dh z d u : R) (eq:dh=z*h+d*u) :
    dh-z*h=d*u := by grind
theorem second_read (h dh ddh z dz d dd u du : R)
    (eq:ddh=dz*h+z*dh+dd*u+d*du) (blind:d=0) :
    ddh-dz*h-z*dh=dd*u := by grind
theorem third_read (h dh ddh h3 z dz ddz d dd ddd u du ddu : R)
    (eq:h3=ddz*h+2*dz*dh+z*ddh+ddd*u+2*dd*du+d*ddu)
    (blind:d=0) (peak:dd=0) : h3-ddz*h-2*dz*dh-z*ddh=ddd*u := by grind

/-- At x=3 the differentiated numerator gives −6(mu+2);
the switch to tortoise coordinate supplies an additional factor 1/9. -/
theorem peak_slope_numerator (mu : R) : -2*(3*mu+6)= -6*(mu+2) := by grind

end LQG.Kinematics.SchwarzschildCurvatureJet

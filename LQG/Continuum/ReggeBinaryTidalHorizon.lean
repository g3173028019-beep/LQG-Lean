import Init.Grind
/-! Finite algebra for a tidally distorted individual time-symmetric
Brill--Lindquist throat. The minimal-surface and null variation
arguments in the companion note are analytic, not imported as axioms. -/
namespace LQG.Continuum.ReggeBinaryTidalHorizon
open Std Lean.Grind
variable {R : Type} [CommRing R]

theorem schwarzschild_radial_gap (s : R) :
    (s+1)^4 - 16*s^2 = (s-1)^2*(s^2+6*s+1) := by grind

def eig (l : R) : R := l*(l+1)
theorem minimized_mode (l w h : R) :
    (eig l+1)*((eig l+1)*w^2+2*(2*l+1)*w*h+3*h^2) =
    ((eig l+1)*w+(2*l+1)*h)^2+(2-eig l)*h^2 := by
  unfold eig; grind

theorem round_dipole_cancellation :
    (3*(1*(1+1)+1)-(2*1+1)^2 : Int)=0 := by decide
theorem round_quadrupole_area :
    ((2-2*(2+1)) / (2*(1+2*(2+1))*(2*2+1)) : Rat) = -(2/35) := by decide +kernel

/-- Scaled inverse of the positive Jacobi operator on the square of the
axisymmetric shear. The derivatives here are explicit coefficients. -/
def rateNumer (z : R) : R := 87-30*z^2+7*z^4
theorem speed_equation (z : R) :
    -(1-z^2)*(-60+84*z^2)+2*z*(-60*z+28*z^3)+rateNumer z =
    147*(1-z^2)^2 := by unfold rateNumer; grind
theorem speed_floor (z : R) :
    rateNumer z-64=(1-z^2)*(23-7*z^2) := by unfold rateNumer; grind
theorem squared_shear_coefficient :
    ((25/49)*(2*(2+1))*(2*(2+1)-2)/2*(4/5) : Rat) = 240/49 := by decide +kernel
theorem area_to_null_focusing :
    ((240/49)/(16*(2/35)) : Rat) = 75/14 := by decide +kernel
/-- The monopole and pole strength come from two sphere means.
Here x,y are reciprocal conformal radii. -/
theorem two_means (a c x y : R) :
    (c+a*x)-(c+a*y)=a*(x-y) ∧ x*(c+a*y)-y*(c+a*x)=c*(x-y) := by
  constructor <;> grind

#print axioms minimized_mode
#print axioms round_quadrupole_area
#print axioms speed_equation
#print axioms area_to_null_focusing
end LQG.Continuum.ReggeBinaryTidalHorizon

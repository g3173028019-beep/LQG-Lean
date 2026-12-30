import Std
/-! Finite su(1,1) expectation/dispersion algebra in the exact
original dust-clock LQC hyperbolic Hamiltonian. Infinite state family
and positive-energy projection obstruction are analytical. -/
namespace LQG.Phenomenology.DustClockApproximateEnergyBounce
open Std Lean.Grind
variable {R : Type} [Field R]

theorem energy_derivative (a k2 : R) :
    a*(2*k2)+2*(-a*k2)=0 := by grind

theorem second_volume_equation (a k0 k1 : R) :
    2*(a*k1+2*k0)=a*(a*k0+2*k1)+(4-a*a)*k0 := by grind

theorem classical_bounce_polynomial (a q e : R) :
    4*q*q-(e-a*q)^2=(4-a*a)*q*q+2*a*e*q-e*e := by grind

theorem bounce_factorization (a q e : R) :
    ((2+a)*q-e)*((2-a)*q+e)=(4-a*a)*q*q+2*a*e*q-e*e := by grind

theorem lorentz_cone_derivative (a k0 k1 k2 : R) :
    2*k0*(2*k2)-2*k1*(-a*k2)-2*k2*(a*k1+2*k0)=0 := by grind

end LQG.Phenomenology.DustClockApproximateEnergyBounce
#print axioms LQG.Phenomenology.DustClockApproximateEnergyBounce.second_volume_equation

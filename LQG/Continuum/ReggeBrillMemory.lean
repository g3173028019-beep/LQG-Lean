import Init.Grind
/-! Boundary primitives for the independent ADM and radiative energies
of arbitrary compact radial Brill profiles, and the electric memory modes. -/
namespace LQG.Continuum.ReggeBrillMemory
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Denominator-cleared derivative of B q/12 - B²/(48 r⁵):
B'=2 r⁴ q, d=q'. This removes the nonlocal quadrupole tail from
the full initial energy, not pointwise from the physical field. -/
theorem quad_energy_primitive (r q d B : R) :
    (2*r^5*(q+r*d)+3*B)^2 + 6*(2*r^5*q-B)^2 -
    4*r^10*(q+r*d)^2 =
    12*r^6*(2*r^4*q^2+B*d) -6*r*B*(2*r^4*q)+15*B^2 := by grind

/-- J'=-2 r q. The bracket is G''/2 for G=r²J; the difference
between its square and the native positive energy is a total derivative. -/
theorem news_energy_primitive (r q d J : R) :
    (J-4*r^2*q-r^2*(q+r*d))^2-r^4*(q+r*d)^2 =
    J^2+2*r*J*(-2*r*q) -
    2*((-2*r*q)*r^3*q+3*J*r^2*q+J*r^3*d) +
    20*r^4*q^2+8*r^5*q*d := by grind

theorem angular_source (z : R) :
    105*(1-z^2)^2-56 = -40*(3*z^2-1)+3*(35*z^4-30*z^2+3) := by grind
theorem solve_memory_modes :
    (12*(-10/21):Rat) = -(40/7) ∧ (180*(1/105):Rat)=12/7 := by decide +kernel
theorem memory_polarization (z : R) :
    (1-z^2)*(60*z^2-180) = -60*(1-z^2)*(3-z^2) := by grind
theorem equatorial_fraction : (-(1:Rat)*(3-0)/4)/2 = -(3/8) := by decide +kernel

#print axioms quad_energy_primitive
#print axioms news_energy_primitive
#print axioms angular_source
end LQG.Continuum.ReggeBrillMemory

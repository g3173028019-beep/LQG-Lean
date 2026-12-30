import Init.Grind
/-! Algebra for the genuine finite Regge oscillator's adiabatic kinetic
and spatial work and the wavelength-sensitive phase correction. -/
namespace LQG.Continuum.ReggeGowdyHighFrequency
theorem frozen_impedance (A b Z : Rat) (h : Z*Z=A*b-b*b/4) :
 Z*Z+(b/2)^2=A*b := by grind
theorem outgoing_variance (A b Z pc usQ : Rat)
 (h : Z^2=A*b-b^2/4) (h1 : pc=Z^2*usQ) :
 pc+b^2*usQ/4=A*b*usQ := by grind
theorem phase_lag_coeff (c q : Rat) :
 c*(q-q^3/24)+c^3*q^3/24 =
 c*q-c*(1-c^2)*q^3/24 := by grind
theorem marked_clock_group (h r t : Rat) (hr : h*r=1) :
 h*(r*t)=t := by grind
theorem balanced_source (k a u p : Rat) :
 (k*a*u)^2+(k*p)^2=k^2*((a*u)^2+p^2) := by grind
#print axioms outgoing_variance
#print axioms phase_lag_coeff
end LQG.Continuum.ReggeGowdyHighFrequency

import Init.Grind
/-! Conservation and residual gauge invariance of endpoint Kasner power
in the reduced physical quantum Gowdy polarization. The distribution,
Bessel asymptotics and joint regulator limit are in the companion note. -/
namespace LQG.Continuum.GowdyQuantumEndpoint
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- t times d(J p+r u)/dt, for p=t u_t, J=J0(wt), r=tw J1(wt). -/
theorem velocity_conserved (t w u p j r : R) :
    (-r)*p + j*(-t^2*w^2*u) + (t^2*w^2*j)*u + r*p = 0 := by grind

/-- Every angular Fourier power is invariant under a change of origin,
although neither of the real Fourier amplitudes is invariant alone. -/
theorem origin_rotation (c s u v : R) :
    (c*u+s*v)^2+(-s*u+c*v)^2=(c^2+s^2)*(u^2+v^2) := by grind

/-- The rescaling P -> sqrt(t/g) P removes the first inverse-frequency
error in the *sum* of the two preferred-vacuum quadrature variances. -/
theorem phase_cancellation (c s h : R) :
    (c+h*s)^2+(s-h*c)^2=(1+h^2)*(c^2+s^2) := by grind

/-- Scaled second-order Debye coefficients: J0 contributes -9 cos/128,
and J1-J0/(2x) contributes +7 sin/128. The squares of the linear
coefficients contribute 2 times the orthogonal amplitude squares. -/
theorem velocity_color (c s : R) :
    (-18)*c^2 + 2*s^2 + 14*s^2 + 2*c^2 = -16*(c^2-s^2) := by grind

/-- Independent centered real Gaussian quadratures of variance v have
fourth moment 3v²; this yields the variance of their half-squared sum. -/
theorem power_second (v : R) :
    3*v^2+2*v*v+3*v^2-4*v^2=4*v^2 := by grind
#print axioms velocity_conserved
#print axioms origin_rotation
end LQG.Continuum.GowdyQuantumEndpoint

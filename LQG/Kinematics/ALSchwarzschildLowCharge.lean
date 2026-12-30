import Std.Tactic

/-! The non-radiative Schwarzschild charges: off-shell spherical mass
balance, finite-shell rotational boundary coordinate, and asymptotic
even-dipole ADM boost flux on a tilted vacuum slice. -/
namespace LQG.Kinematics.SchwarzschildLowCharge
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Radius r, s=d_l r, normal-radius velocity u; rr is s', up is u'.
The right-hand Hamiltonian and momentum residuals have no division by s. -/
theorem spherical_mass_balance (r s u rr up k : R) :
    s*(1+u^2-s^2)+2*r*(u*up-s*rr) =
    s*(1-s^2-2*r*rr+2*r*k*u+u^2)+2*r*u*(up-s*k) := by grind

/-- Under an axial angular diffeomorphism, h_r/r² changes by the
negative radial derivative of ξ/r². t=1/r. -/
theorem relative_angle_density (t hr xi xip : R) :
    t^2*(hr-xip+2*t*xi)-t^2*hr= -(t^2*xip-2*t^3*xi) := by grind

/-- χ=h_t/r², k_r=(−h_t'+2h_t/r)/(2√f); J fixes the first Kerr
term, while an r² rigid rotation drops out. Multiplying by r²
eliminates the only inverse radius. -/
theorem frame_dragging_shift (r z JG c : R) (hz:r*z=1) :
    -(2*JG*z^2+2*c*r)+2*z*(-2*JG*z+c*r^2) = -6*JG*z^2 := by grind

/-- For a tilted Schwarzschild slice with v·n=t the leading
trace of r²K_ij/M is −t.  This contraction uses |n|²=1. -/
theorem tilt_trace (t n2 : R) (hn:n2=1) :
    -6*t+3*n2*t+2*t= -t := by grind
/-- Contract (K_ij−tr K δ_ij) with n^j, one component at a time. -/
theorem tilt_momentum (t ni vi n2 : R) (hn:n2=1) :
    -2*ni*t+3*ni*n2*t+ni*t+vi*n2+ni*t=3*ni*t+vi := by grind
/-- Spherical isotropy gives 3 ∫n_i(v·n)=4πv_i. -/
theorem sphere_boost (pi4 vi nt : R) (h:3*nt=pi4*vi) :
    3*nt+pi4*vi=2*pi4*vi := by grind

#print axioms spherical_mass_balance
#print axioms relative_angle_density
#print axioms frame_dragging_shift
#print axioms tilt_momentum
end LQG.Kinematics.SchwarzschildLowCharge

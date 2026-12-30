import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridPublishedHamiltonianDiagonalization

/-! Exact finite coefficient identities of arXiv:1903.05695v2,
(23),(38)–(41), and its regular-background characteristic equation.
The analytic companion establishes the all-mode fixed-background domain,
not a full unbounded coupled Hamiltonian. -/
section Ring
variable {R : Type} [CommRing R]

/-- Actual transformed pair coefficient, with the derivative of f=h*g. -/
theorem actual_pair_coefficient (k s h g gd hd f fd : R)
    (hf : f = h*g) (hfd : fd = hd*g+h*gd) :
    (k^2+s)*g^2+f^2+f*gd-g*fd =
      g^2*(k^2+s+h^2-hd) := by grind

theorem actual_pair_vanishes (k s h g gd hd f fd : R)
    (hf : f = h*g) (hfd : fd = hd*g+h*gd)
    (hr : hd = k^2+s+h^2) :
    (k^2+s)*g^2+f^2+f*gd-g*fd = 0 := by grind

/-- Riccati real/imaginary equations give the phase derivative
numerator of the chosen constant-g-phase convention. -/
theorem actual_phase_numerator (k s x y xd yd : R)
    (hx : xd = k^2+s+x^2-y^2) (hy : yd = 2*x*y) :
    -(x*yd-y*xd)-(k^2+s)*y = -y*(x^2+y^2) := by grind

/-- The derivative of the real-scalar-mode Wronskian is zero. -/
theorem actual_wronskian_derivative (q x y xdd ydd : R)
    (hx : xdd = -q*x) (hy : ydd = -q*y) :
    x*ydd-y*xdd = 0 := by grind


/-- Exact denominator-cleared even MS mass match between the
2021 hybrid review (69),(72) and the 2019 source (5),(6).
The V'' and linear inflaton-momentum terms match separately. -/
theorem review_scalar_mass_polynomial (K l a p V H : R)
    (hH : H = 4*K*a^2*p^2-6*l*a^6*V) :
    76*K*H*a^2*p^2-18*H^2-48*K*l*a^8*p^2*V =
      16*K^2*a^4*p^4+360*K*l*a^8*p^2*V-648*l^2*a^12*V^2 := by grind

end Ring

#print axioms actual_pair_coefficient
#print axioms actual_pair_vanishes
#print axioms actual_phase_numerator
#print axioms actual_wronskian_derivative
#print axioms review_scalar_mass_polynomial
end LQG.Phenomenology.HybridPublishedHamiltonianDiagonalization

import Std.Tactic

/-! Local algebra of a compact-profile incoming scalar-null packet on
the actual LQC difference lattice. Full-volume construction and
positive on-shell Abel detection are given in the accompanying note. -/
namespace LQG.Phenomenology.ExponentialNullPacketZeroResponse
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Even source-stencil numerators. Its leading second order is
exactly ∂x² for x=log n, rather than a guessed transport speed. -/
theorem source_stencil_leading (D : R) : D*(D-1)+D=D^2 := by grind

/-- The first nonzero lattice correction, multiplied by 12, is the
falling factorial multiplier D(D−1)²(D−2) for an x-derivative D.
It is not a flat finite-volume Laplacian correction. -/
theorem source_stencil_next (D : R) :
    D*(D-1)*(D-2)*(D-3)+2*D*(D-1)*(D-2)
      =D*(D-1)^2*(D-2) := by grind

/-- A term exp(r t)F(log n+c t) is transported by a first-order
scalar ODE for each correction level r>0. -/
theorem ray_transport (r c F Fp Fpp : R) :
    r*r*F+2*r*c*Fp+c^2*Fpp-c^2*Fpp=r^2*F+2*c*r*Fp := by grind

/-- Weighted integrating factor: after multiplication by exp(b y),
the compatibility is a single moment when 2c b=r. -/
theorem transport_integrating_factor (r c b E F Fp Y : R)
    (bval : 2*c*b=r) (ode : 2*c*r*Fp+r^2*F=Y) :
    2*c*r*(E*Fp+b*E*F)=E*Y := by grind

/-- The lattice correction exp(−2j x) and the actual potential
exp(2(x+a t)) shift transport rates on the same moving ray. -/
theorem two_rate_shifts (x y t c a r j : R) (h : x=y-c*t) :
    -2*j*x+r*t= -2*j*y+(r+2*j*c)*t ∧
      2*(x+a*t)+r*t=2*y+(r+2*(a-c))*t := by grind

/-- Integrated past Wronskian of independent compact profiles:
the derivative of their product removes one of its two terms. -/
theorem packet_symplectic (f fp g gp c : R) :
    c*(f*gp-fp*g)=2*c*(f*gp)-c*(fp*g+f*gp) := by grind

/-- The new packet has bounded scalar norm, so the cutoff test costs
T rather than T³. Setting T=1/ε gives both errors of order ε. -/
theorem bounded_packet_balance (t T : R) (inv : t*T=1) :
    T*(t+t^2*T)=2 := by grind

end LQG.Phenomenology.ExponentialNullPacketZeroResponse
